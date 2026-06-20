/* sqUnixWayland.c -- Wayland display plugin for OpenSmalltalk VM
 *
 * Implements the SqDisplay vtable for Wayland compositors.
 * Replaces X11 with wl_display + xdg-shell + wl_shm + xkbcommon.
 *
 * Select at launch: squeak -vm display=Wayland myimage.image
 */

#include "sq.h"
#include "sqMemoryAccess.h"
#include "sqUnixCharConv.h"
#include "sqUnixDisplayHelpers.h"
#include "sqUnixGlobals.h"
#include "sqUnixMain.h"
#include "sqaio.h"
#include "wayland-client-protocol.h"
#include "wayland-util.h"

#include <errno.h>
#include <fcntl.h>
#include <linux/input-event-codes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/timerfd.h>
#include <unistd.h>

#define REALIZE_OPENGL_H 1
#include "SqDisplay.h"
#include "SqModule.h"

#include "xdg-shell-client-protocol.h"
#include <wayland-client.h>
#include <wayland-cursor.h>
#include <xkbcommon/xkbcommon.h>

#ifdef DEBUG
#define DPRINTF printf
#else
static void DPRINTF(char *fmt, ...) {}
#endif

#if defined(ioMSecs)
#undef ioMSecs
#endif
extern unsigned int ioMSecs(void);

#define VMOPTION(arg) "-" arg

/* ========================================================================= */
/* Plugin state                                                               */
/* ========================================================================= */

static int headless = 0;
static int fullScreen = 0;
static int noTitle = 0;

/* --- Wayland connection --- */
static struct wl_display *wlDisplay = NULL;
static struct wl_registry *wlRegistry = NULL;
static int wlFd = -1;
static int isConnected = 0;

/* --- Compositor globals --- */
static struct wl_compositor *wlCompositor = NULL;
static struct wl_shm *wlShm = NULL;
static struct wl_seat *wlSeat = NULL;
static struct wl_output *wlOutput = NULL;

/* --- Window (xdg-shell) --- */
static struct wl_surface *wlSurface = NULL;
static struct xdg_wm_base *xdgWmBase = NULL;
static struct xdg_surface *xdgSurface = NULL;
static struct xdg_toplevel *xdgToplevel = NULL;

/* --- Display geometry --- */
static int stWidth = 640;
static int stHeight = 480;
static int xWidth = 640;
static int xHeight = 480;
static int scrW = 0;
static int scrH = 0;

/* --- Shared memory buffer --- */
static struct wl_shm_pool *wlShmPool = NULL;
static struct wl_buffer *wlBuffer = NULL;
static void *shmData = NULL;
static int shmSize = 0;
static int shmFd = -1;
static int bufWidth = 0;
static int bufHeight = 0;

/* --- Window state --- */
static int windowConfigured = 0;

/* --- Input objects --- */
static struct wl_pointer *wlPointer = NULL;
static struct wl_keyboard *wlKeyboard = NULL;
static uint32_t pointerSerial = 0;

/* --- Cursor --- */
static struct wl_cursor_theme *cursorTheme = NULL;
static struct wl_surface *cursorSurface = NULL;
static struct wl_buffer *cursorBuffer = NULL; /* current custom cursor buffer */

/* --- Keyboard (xkb) --- */
static struct xkb_context *xkbContext = NULL;
static struct xkb_keymap *xkbKeymap = NULL;
static struct xkb_state *xkbState = NULL;

/* --- Key repeat --- */
static int32_t repeatRate = 25;
static int32_t repeatDelay = 600;
static uint32_t repeatKey = 0;
static int repeatActive = 0;
static int repeatTimerFd = -1;

/* --- Clipboard --- */
static struct wl_data_device_manager *wlDataDeviceManager = NULL;
static struct wl_data_device *wlDataDevice = NULL;
static struct wl_data_source *wlDataSource = NULL;
static struct wl_data_offer *currentDataOffer = NULL;

static char *clipboardData = NULL;
static int clipboardDataSize = 0;

/* --- HiDPI --- */
static int outputScale = 1;

/* ========================================================================= */
/* Event system                                                               */
/* ========================================================================= */

#define recordKeystroke(ignored) 0
#include "sqUnixEvent.c"

/* ========================================================================= */
/* Forward declarations                                                       */
/* ========================================================================= */

static void wlHandler(int fd, void *data, int flags);
static void repeatHandler(int fd, void *data, int flags);
static void startKeyRepeat(uint32_t key);
static void stopKeyRepeat(void);

/* ========================================================================= */
/* Shared memory helpers                                                      */
/* ========================================================================= */

static int create_shm_file(size_t size) {
    int fd = memfd_create("squeak-wayland", MFD_CLOEXEC);
    if (fd < 0)
        return -1;
    if (ftruncate(fd, size) < 0) {
        close(fd);
        return -1;
    }
    return fd;
}

static int ensureBuffer(int width, int height) {
    int stride = width * 4;
    int size = stride * height;

    if (shmData && shmSize >= size && bufWidth == width && bufHeight == height)
        return 1;

    /* Tear down old buffer */
    if (wlBuffer) {
        wl_buffer_destroy(wlBuffer);
        wlBuffer = NULL;
    }
    if (wlShmPool) {
        wl_shm_pool_destroy(wlShmPool);
        wlShmPool = NULL;
    }
    if (shmData) {
        munmap(shmData, shmSize);
        shmData = NULL;
    }
    if (shmFd >= 0) {
        close(shmFd);
        shmFd = -1;
    }

    shmFd = create_shm_file(size);
    if (shmFd < 0)
        return 0;

    shmData = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED, shmFd, 0);
    if (shmData == MAP_FAILED) {
        shmData = NULL;
        close(shmFd);
        shmFd = -1;
        return 0;
    }
    shmSize = size;

    wlShmPool = wl_shm_create_pool(wlShm, shmFd, size);
    wlBuffer = wl_shm_pool_create_buffer(wlShmPool, 0, width, height, stride,
                                         WL_SHM_FORMAT_XRGB8888);
    bufWidth = width;
    bufHeight = height;
    return 1;
}

/* ========================================================================= */
/* Keysym → Squeak keycode translation                                        */
/* ========================================================================= */

static int keysymToSqueakKey(xkb_keysym_t sym) {
    switch (sym) {
    case XKB_KEY_Left:
        return 28;
    case XKB_KEY_Up:
        return 30;
    case XKB_KEY_Right:
        return 29;
    case XKB_KEY_Down:
        return 31;
    case XKB_KEY_Home:
        return 1;
    case XKB_KEY_End:
        return 4;
    case XKB_KEY_Insert:
        return 5;
    case XKB_KEY_Prior:
        return 11; /* Page Up */
    case XKB_KEY_Next:
        return 12; /* Page Down */
    case XKB_KEY_BackSpace:
        return 8;
    case XKB_KEY_Tab:
        return 9;
    case XKB_KEY_ISO_Left_Tab:
        return 9;
    case XKB_KEY_Return:
        return 13;
    case XKB_KEY_KP_Enter:
        return 13;
    case XKB_KEY_Escape:
        return 27;
    case XKB_KEY_Delete:
        return 127;

    case XKB_KEY_KP_Left:
        return 28;
    case XKB_KEY_KP_Up:
        return 30;
    case XKB_KEY_KP_Right:
        return 29;
    case XKB_KEY_KP_Down:
        return 31;
    case XKB_KEY_KP_Home:
        return 1;
    case XKB_KEY_KP_End:
        return 4;
    case XKB_KEY_KP_Insert:
        return 5;
    case XKB_KEY_KP_Prior:
        return 11;
    case XKB_KEY_KP_Next:
        return 12;
    case XKB_KEY_KP_Delete:
        return 127;

    default:
        return -1;
    }
}

/* ========================================================================= */
/* Output listener (screen geometry, HiDPI)                                   */
/* ========================================================================= */

static void output_geometry(void *data, struct wl_output *output, int32_t x,
                            int32_t y, int32_t pw, int32_t ph, int32_t subpixel,
                            const char *make, const char *model,
                            int32_t transform) {
    (void)data;
    (void)output;
    (void)x;
    (void)y;
    (void)pw;
    (void)ph;
    (void)subpixel;
    (void)make;
    (void)model;
    (void)transform;
}

static void output_mode(void *data, struct wl_output *output, uint32_t flags,
                        int32_t w, int32_t h, int32_t refresh) {
    (void)data;
    (void)output;
    (void)refresh;
    if (flags & WL_OUTPUT_MODE_CURRENT) {
        scrW = w;
        scrH = h;
    }
}

static void output_done(void *data, struct wl_output *output) {
    (void)data;
    (void)output;
}

static void output_scale(void *data, struct wl_output *output, int32_t factor) {
    (void)data;
    (void)output;
    outputScale = factor;
}

static const struct wl_output_listener output_listener = {
    .geometry = output_geometry,
    .mode = output_mode,
    .done = output_done,
    .scale = output_scale,
};

/* ========================================================================= */
/* XDG WM Base listener                                                       */
/* ========================================================================= */

static void xdg_wm_base_ping(void *data, struct xdg_wm_base *base,
                             uint32_t serial) {
    (void)data;
    xdg_wm_base_pong(base, serial);
}

static const struct xdg_wm_base_listener xdg_wm_base_listener = {
    .ping = xdg_wm_base_ping,
};

/* ========================================================================= */
/* XDG Surface / Toplevel listeners                                           */
/* ========================================================================= */

static void xdg_surface_handle_configure(void *data,
                                         struct xdg_surface *surface,
                                         uint32_t serial) {
    (void)data;
    xdg_surface_ack_configure(surface, serial);
    windowConfigured = 1;
}

static const struct xdg_surface_listener xdg_surface_listener = {
    .configure = xdg_surface_handle_configure,
};

static void xdg_toplevel_handle_configure(void *data,
                                          struct xdg_toplevel *toplevel,
                                          int32_t width, int32_t height,
                                          struct wl_array *states) {
    (void)data;
    (void)toplevel;
    (void)states;
    if (width > 0 && height > 0) {
        xWidth = width * outputScale;
        xHeight = height * outputScale;
    }
}

static void xdg_toplevel_handle_close(void *data,
                                      struct xdg_toplevel *toplevel) {
    (void)data;
    (void)toplevel;
    recordWindowEvent(WindowEventClose, 0, 0, 0, 0, 1);
}

static const struct xdg_toplevel_listener xdg_toplevel_listener = {
    .configure = xdg_toplevel_handle_configure,
    .close = xdg_toplevel_handle_close,
};

/* ========================================================================= */
/* Pointer (mouse) listener                                                   */
/* ========================================================================= */

/* Map the surface coordinates to the squeak ones.
 * The input coordinates are surface-local, need to use outputScale
 * factor to map it to squeak ones.
 */
static void mousePositionUpdate(wl_fixed_t sx, wl_fixed_t sy) {
    mousePosition.x = wl_fixed_to_int(sx) * outputScale;
    mousePosition.y = wl_fixed_to_int(sy) * outputScale;
}

static void pointer_enter(void *data, struct wl_pointer *pointer,
                          uint32_t serial, struct wl_surface *surface,
                          wl_fixed_t sx, wl_fixed_t sy) {
    (void)data;
    (void)pointer;
    (void)surface;
    pointerSerial = serial;
    mousePositionUpdate(sx, sy);
    /* Re-apply cursor on enter */
    if (cursorSurface)
        wl_pointer_set_cursor(wlPointer, serial, cursorSurface, 0, 0);
}

static void pointer_leave(void *data, struct wl_pointer *pointer,
                          uint32_t serial, struct wl_surface *surface) {
    (void)data;
    (void)pointer;
    (void)serial;
    (void)surface;
}

static void pointer_motion(void *data, struct wl_pointer *pointer,
                           uint32_t time, wl_fixed_t sx, wl_fixed_t sy) {
    (void)data;
    (void)pointer;
    (void)time;
    mousePositionUpdate(sx, sy);
    recordMouseEvent();
}

static void pointer_button(void *data, struct wl_pointer *pointer,
                           uint32_t serial, uint32_t time, uint32_t button,
                           uint32_t state) {
    (void)data;
    (void)pointer;
    (void)serial;
    (void)time;
    int sqBtn = 0;
    switch (button) {
    case BTN_LEFT:
        sqBtn = RedButtonBit;
        break;
    case BTN_RIGHT:
        sqBtn = BlueButtonBit;
        break;
    case BTN_MIDDLE:
        sqBtn = YellowButtonBit;
        break;
    }
    if (swapBtn && (sqBtn == YellowButtonBit || sqBtn == BlueButtonBit))
        sqBtn ^= (YellowButtonBit | BlueButtonBit);

    if (state == WL_POINTER_BUTTON_STATE_PRESSED)
        buttonState |= sqBtn;
    else
        buttonState &= ~sqBtn;
    recordMouseEvent();
}

static void pointer_axis(void *data, struct wl_pointer *pointer, uint32_t time,
                         uint32_t axis, wl_fixed_t value) {
    (void)data;
    (void)pointer;
    (void)time;
    int delta = wl_fixed_to_int(value);
    if (delta == 0)
        delta = (wl_fixed_to_double(value) > 0) ? 1 : -1;

    if (sendWheelEvents()) {
        if (axis == WL_POINTER_AXIS_VERTICAL_SCROLL)
            recordMouseWheelEvent(0, -delta * 10);
        else
            recordMouseWheelEvent(delta * 10, 0);
    } else {
        /* Emulate arrow keys for older images */
        if (axis == WL_POINTER_AXIS_VERTICAL_SCROLL) {
            int keyCode = (delta > 0) ? 31 : 30; /* down : up */
            int mods = modifierState | (CtrlKeyBit | OptionKeyBit |
                                        CommandKeyBit | ShiftKeyBit);
            recordKeyboardEvent(keyCode, EventKeyDown, mods, keyCode);
            recordKeyboardEvent(keyCode, EventKeyChar, mods, keyCode);
            recordKeyboardEvent(keyCode, EventKeyUp, mods, keyCode);
        }
    }
}

static void pointer_frame(void *data, struct wl_pointer *pointer) {
    (void)data;
    (void)pointer;
}

static void pointer_axis_source(void *data, struct wl_pointer *pointer,
                                uint32_t axis_source) {
    (void)data;
    (void)pointer;
    (void)axis_source;
}

static void pointer_axis_stop(void *data, struct wl_pointer *pointer,
                              uint32_t time, uint32_t axis) {
    (void)data;
    (void)pointer;
    (void)time;
    (void)axis;
}

static void pointer_axis_discrete(void *data, struct wl_pointer *pointer,
                                  uint32_t axis, int32_t discrete) {
    (void)data;
    (void)pointer;
    (void)axis;
    (void)discrete;
}

static const struct wl_pointer_listener pointer_listener = {
    .enter = pointer_enter,
    .leave = pointer_leave,
    .motion = pointer_motion,
    .button = pointer_button,
    .axis = pointer_axis,
    .frame = pointer_frame,
    .axis_source = pointer_axis_source,
    .axis_stop = pointer_axis_stop,
    .axis_discrete = pointer_axis_discrete,
};

/* ========================================================================= */
/* Keyboard listener                                                          */
/* ========================================================================= */

static void keyboard_keymap(void *data, struct wl_keyboard *keyboard,
                            uint32_t format, int32_t fd, uint32_t size) {
    (void)data;
    (void)keyboard;
    if (format != WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1) {
        close(fd);
        return;
    }
    char *map_str = mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (map_str == MAP_FAILED) {
        close(fd);
        return;
    }

    if (!xkbContext)
        xkbContext = xkb_context_new(XKB_CONTEXT_NO_FLAGS);

    if (xkbKeymap)
        xkb_keymap_unref(xkbKeymap);
    xkbKeymap = xkb_keymap_new_from_string(xkbContext, map_str,
                                           XKB_KEYMAP_FORMAT_TEXT_V1,
                                           XKB_KEYMAP_COMPILE_NO_FLAGS);
    munmap(map_str, size);
    close(fd);

    if (xkbState)
        xkb_state_unref(xkbState);
    xkbState = xkb_state_new(xkbKeymap);
}

static void keyboard_enter(void *data, struct wl_keyboard *keyboard,
                           uint32_t serial, struct wl_surface *surface,
                           struct wl_array *keys) {
    (void)data;
    (void)keyboard;
    (void)serial;
    (void)surface;
    (void)keys;
    recordWindowEvent(WindowEventActivated, 0, 0, 0, 0, 1);
}

static void keyboard_leave(void *data, struct wl_keyboard *keyboard,
                           uint32_t serial, struct wl_surface *surface) {
    (void)data;
    (void)keyboard;
    (void)serial;
    (void)surface;
    recordWindowEvent(WindowEventDeactivated, 0, 0, 0, 0, 1);
    repeatActive = 0;
    stopKeyRepeat();
}

static void keyboard_modifiers(void *data, struct wl_keyboard *keyboard,
                               uint32_t serial, uint32_t mods_depressed,
                               uint32_t mods_latched, uint32_t mods_locked,
                               uint32_t group) {
    (void)data;
    (void)keyboard;
    (void)serial;
    if (!xkbState)
        return;
    xkb_state_update_mask(xkbState, mods_depressed, mods_latched, mods_locked,
                          0, 0, group);

    modifierState = 0;
    if (xkb_state_mod_name_is_active(xkbState, XKB_MOD_NAME_SHIFT,
                                     XKB_STATE_MODS_EFFECTIVE))
        modifierState |= ShiftKeyBit;
    if (xkb_state_mod_name_is_active(xkbState, XKB_MOD_NAME_CTRL,
                                     XKB_STATE_MODS_EFFECTIVE))
        modifierState |= CtrlKeyBit;
    if (xkb_state_mod_name_is_active(xkbState, XKB_MOD_NAME_ALT,
                                     XKB_STATE_MODS_EFFECTIVE))
        modifierState |=
            CommandKeyBit; /* Alt → Cmd (matches X11 default mapping) */
    if (xkb_state_mod_name_is_active(xkbState, XKB_MOD_NAME_LOGO,
                                     XKB_STATE_MODS_EFFECTIVE))
        modifierState |= OptionKeyBit; /* Super → Option */
}

static void keyboard_key(void *data, struct wl_keyboard *keyboard,
                         uint32_t serial, uint32_t time, uint32_t key,
                         uint32_t state) {
    (void)data;
    (void)keyboard;
    (void)serial;
    (void)time;
    if (!xkbState)
        return;

    uint32_t keycode = key + 8; /* evdev → xkb offset */
    xkb_keysym_t sym = xkb_state_key_get_one_sym(xkbState, keycode);
    uint32_t ucs4 = xkb_state_key_get_utf32(xkbState, keycode);

    int keyCode = keysymToSqueakKey(sym);
    if (keyCode < 0 && ucs4 > 0 && ucs4 < 128)
        keyCode = ucs4;

    if (state == WL_KEYBOARD_KEY_STATE_PRESSED) {
        if (keyCode >= 0 || ucs4 > 0) {
            int kc = (keyCode >= 0) ? keyCode : 0;
            recordKeyboardEvent(kc, EventKeyDown, modifierState, ucs4);
            if (ucs4)
                recordKeyboardEvent(kc, EventKeyChar, modifierState, ucs4);
        }
        repeatKey = key;
        repeatActive = 1;
        startKeyRepeat(key);
    } else {
        if (keyCode >= 0 || ucs4 > 0) {
            int kc = (keyCode >= 0) ? keyCode : 0;
            recordKeyboardEvent(kc, EventKeyUp, modifierState, ucs4);
        }
        if (key == repeatKey) {
            repeatActive = 0;
            stopKeyRepeat();
        }
    }
}

static void keyboard_repeat_info(void *data, struct wl_keyboard *keyboard,
                                 int32_t rate, int32_t delay) {
    (void)data;
    (void)keyboard;
    repeatRate = rate;
    repeatDelay = delay;
}

static const struct wl_keyboard_listener keyboard_listener = {
    .keymap = keyboard_keymap,
    .enter = keyboard_enter,
    .leave = keyboard_leave,
    .key = keyboard_key,
    .modifiers = keyboard_modifiers,
    .repeat_info = keyboard_repeat_info,
};

/* ========================================================================= */
/* Key repeat via timerfd                                                     */
/* ========================================================================= */

static void startKeyRepeat(uint32_t key) {
    if (repeatRate <= 0)
        return;
    if (repeatTimerFd < 0) {
        repeatTimerFd =
            timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
        if (repeatTimerFd < 0)
            return;
        aioEnable(repeatTimerFd, 0, AIO_EXT);
    }
    struct itimerspec ts = {
        .it_value = {.tv_sec = repeatDelay / 1000,
                     .tv_nsec = (repeatDelay % 1000) * 1000000L},
        .it_interval = {.tv_sec = 0, .tv_nsec = 1000000000L / repeatRate}};
    timerfd_settime(repeatTimerFd, 0, &ts, NULL);
    aioHandle(repeatTimerFd, repeatHandler, AIO_RX);
}

static void stopKeyRepeat(void) {
    if (repeatTimerFd >= 0) {
        struct itimerspec ts = {{0, 0}, {0, 0}};
        timerfd_settime(repeatTimerFd, 0, &ts, NULL);
    }
}

static void repeatHandler(int fd, void *data, int flags) {
    (void)data;
    (void)flags;
    uint64_t expirations;
    if (read(fd, &expirations, sizeof(expirations)) < 0)
        return;
    if (repeatActive && xkbState) {
        uint32_t keycode = repeatKey + 8;
        xkb_keysym_t sym = xkb_state_key_get_one_sym(xkbState, keycode);
        uint32_t ucs4 = xkb_state_key_get_utf32(xkbState, keycode);
        int keyCode = keysymToSqueakKey(sym);
        if (keyCode < 0 && ucs4 > 0 && ucs4 < 128)
            keyCode = ucs4;
        if (keyCode >= 0 || ucs4 > 0)
            recordKeyboardEvent((keyCode >= 0) ? keyCode : 0, EventKeyChar,
                                modifierState, ucs4);
    }
    aioHandle(repeatTimerFd, repeatHandler, AIO_RX);
}

/* ========================================================================= */
/* Seat listener                                                              */
/* ========================================================================= */

static void seat_capabilities(void *data, struct wl_seat *seat, uint32_t caps) {
    (void)data;
    if ((caps & WL_SEAT_CAPABILITY_POINTER) && !wlPointer) {
        wlPointer = wl_seat_get_pointer(seat);
        wl_pointer_add_listener(wlPointer, &pointer_listener, NULL);
    } else if (!(caps & WL_SEAT_CAPABILITY_POINTER) && wlPointer) {
        wl_pointer_release(wlPointer);
        wlPointer = NULL;
    }
    if ((caps & WL_SEAT_CAPABILITY_KEYBOARD) && !wlKeyboard) {
        wlKeyboard = wl_seat_get_keyboard(seat);
        wl_keyboard_add_listener(wlKeyboard, &keyboard_listener, NULL);
    } else if (!(caps & WL_SEAT_CAPABILITY_KEYBOARD) && wlKeyboard) {
        wl_keyboard_release(wlKeyboard);
        wlKeyboard = NULL;
    }
}

static void seat_name(void *data, struct wl_seat *seat, const char *name) {
    (void)data;
    (void)seat;
    (void)name;
}

static const struct wl_seat_listener seat_listener = {
    .capabilities = seat_capabilities,
    .name = seat_name,
};

/* ========================================================================= */
/* Data device / clipboard listeners                                          */
/* ========================================================================= */

/* Data source listener — compositor asks us to provide data */
static void data_source_target(void *data, struct wl_data_source *source,
                               const char *mime_type) {
    (void)data;
    (void)source;
    (void)mime_type;
}

static void data_source_send(void *data, struct wl_data_source *source,
                             const char *mime_type, int32_t fd) {
    (void)data;
    (void)source;
    (void)mime_type;
    if (clipboardData && clipboardDataSize > 0) {
        ssize_t remaining = clipboardDataSize;
        const char *p = clipboardData;
        while (remaining > 0) {
            ssize_t n = write(fd, p, remaining);
            if (n < 0) {
                if (errno == EINTR)
                    continue;
                break;
            }
            p += n;
            remaining -= n;
        }
    }
    close(fd);
}

static void data_source_cancelled(void *data, struct wl_data_source *source) {
    (void)data;
    wl_data_source_destroy(source);
    if (source == wlDataSource)
        wlDataSource = NULL;
}

static void data_source_dnd_drop_performed(void *data,
                                           struct wl_data_source *source) {
    (void)data;
    (void)source;
}

static void data_source_dnd_finished(void *data,
                                     struct wl_data_source *source) {
    (void)data;
    (void)source;
}

static void data_source_action(void *data, struct wl_data_source *source,
                               uint32_t dnd_action) {
    (void)data;
    (void)source;
    (void)dnd_action;
}

static const struct wl_data_source_listener data_source_listener = {
    .target = data_source_target,
    .send = data_source_send,
    .cancelled = data_source_cancelled,
    .dnd_drop_performed = data_source_dnd_drop_performed,
    .dnd_finished = data_source_dnd_finished,
    .action = data_source_action,
};

/* Data device listener — clipboard and DnD */
static void data_device_data_offer(void *data, struct wl_data_device *device,
                                   struct wl_data_offer *offer) {
    (void)data;
    (void)device;
    // DnD from outside not supported at the moment.
}

static void data_device_enter(void *data, struct wl_data_device *device,
                              uint32_t serial, struct wl_surface *surface,
                              wl_fixed_t x, wl_fixed_t y,
                              struct wl_data_offer *offer) {
    (void)data;
    (void)device;
    (void)serial;
    (void)surface;
}

static void data_device_leave(void *data, struct wl_data_device *device) {
    (void)data;
    (void)device;
}

static void data_device_motion(void *data, struct wl_data_device *device,
                               uint32_t time, wl_fixed_t x, wl_fixed_t y) {
    (void)data;
    (void)device;
    (void)time;
}

static void data_device_drop(void *data, struct wl_data_device *device) {
    (void)data;
    (void)device;
}

static void data_device_selection(void *data, struct wl_data_device *device,
                                  struct wl_data_offer *offer) {
    (void)data;
    (void)device;
    currentDataOffer = offer;
}

static const struct wl_data_device_listener data_device_listener = {
    .data_offer = data_device_data_offer,
    .enter = data_device_enter,
    .leave = data_device_leave,
    .motion = data_device_motion,
    .drop = data_device_drop,
    .selection = data_device_selection,
};

/* ========================================================================= */
/* Registry listener                                                          */
/* ========================================================================= */

static void registry_global(void *data, struct wl_registry *reg, uint32_t name,
                            const char *interface, uint32_t version) {
    (void)data;
    if (!strcmp(interface, wl_compositor_interface.name)) {
        wlCompositor = wl_registry_bind(reg, name, &wl_compositor_interface,
                                        (version < 4) ? version : 4);
    } else if (!strcmp(interface, wl_shm_interface.name)) {
        wlShm = wl_registry_bind(reg, name, &wl_shm_interface, 1);
    } else if (!strcmp(interface, xdg_wm_base_interface.name)) {
        xdgWmBase = wl_registry_bind(reg, name, &xdg_wm_base_interface, 1);
        xdg_wm_base_add_listener(xdgWmBase, &xdg_wm_base_listener, NULL);
    } else if (!strcmp(interface, wl_seat_interface.name)) {
        wlSeat = wl_registry_bind(reg, name, &wl_seat_interface,
                                  (version < 5) ? version : 5);
        wl_seat_add_listener(wlSeat, &seat_listener, NULL);
    } else if (!strcmp(interface, wl_output_interface.name)) {
        wlOutput = wl_registry_bind(reg, name, &wl_output_interface,
                                    (version < 2) ? version : 2);
        wl_output_add_listener(wlOutput, &output_listener, NULL);
    } else if (!strcmp(interface, wl_data_device_manager_interface.name)) {
        wlDataDeviceManager =
            wl_registry_bind(reg, name, &wl_data_device_manager_interface,
                             (version < 3) ? version : 3);
    }
}

static void registry_global_remove(void *data, struct wl_registry *reg,
                                   uint32_t name) {
    (void)data;
    (void)reg;
    (void)name;
}

static const struct wl_registry_listener registry_listener = {
    .global = registry_global,
    .global_remove = registry_global_remove,
};

/* ========================================================================= */
/* AIO handler for Wayland events                                             */
/* ========================================================================= */

static void wlHandler(int fd, void *data, int flags) {
    (void)fd;
    (void)data;
    (void)flags;
    if (wl_display_prepare_read(wlDisplay) == 0) {
        wl_display_read_events(wlDisplay);
    }
    wl_display_dispatch_pending(wlDisplay);
    wl_display_flush(wlDisplay);
    aioHandle(wlFd, wlHandler, AIO_RX);
}

/* ========================================================================= */
/* display_* function implementations                                        */
/* ========================================================================= */

static char *display_winSystemName(void) { return "Wayland"; }

static void display_winInit(void) {
    if (!strcmp(argVec[0], "headlessSqueak"))
        headless = 1;
}

static void display_winOpen(int argc, char *dropFiles[]) {
    (void)argc;
    (void)dropFiles;
    if (headless)
        return;

    /* 1. Connect to compositor */
    wlDisplay = wl_display_connect(NULL);
    if (!wlDisplay) {
        fprintf(stderr,
                "vm-display-Wayland: cannot connect to Wayland compositor\n");
        exit(1);
    }

    /* 2. Get registry, bind globals */
    wlRegistry = wl_display_get_registry(wlDisplay);
    wl_registry_add_listener(wlRegistry, &registry_listener, NULL);
    wl_display_roundtrip(wlDisplay);
    wl_display_roundtrip(wlDisplay);

    if (!wlCompositor || !wlShm || !xdgWmBase) {
        fprintf(stderr,
                "vm-display-Wayland: missing required Wayland globals "
                "(compositor=%p shm=%p xdg_wm_base=%p)\n",
                (void *)wlCompositor, (void *)wlShm, (void *)xdgWmBase);
        exit(1);
    }

    /* Set up data device for clipboard / DnD */
    if (wlDataDeviceManager && wlSeat) {
        wlDataDevice =
            wl_data_device_manager_get_data_device(wlDataDeviceManager, wlSeat);
        wl_data_device_add_listener(wlDataDevice, &data_device_listener, NULL);
    }

    /* 3. Create surface + xdg window */
    wlSurface = wl_compositor_create_surface(wlCompositor);
    xdgSurface = xdg_wm_base_get_xdg_surface(xdgWmBase, wlSurface);
    xdg_surface_add_listener(xdgSurface, &xdg_surface_listener, NULL);
    xdgToplevel = xdg_surface_get_toplevel(xdgSurface);
    xdg_toplevel_add_listener(xdgToplevel, &xdg_toplevel_listener, NULL);
    xdg_toplevel_set_title(xdgToplevel, shortImageName);
    xdg_toplevel_set_app_id(xdgToplevel, "squeak");

    /* Determine initial size */
    int savedSize = getSavedWindowSize();
    if (savedSize) {
        stWidth = (unsigned)savedSize >> 16;
        stHeight = savedSize & 0xFFFF;
    }
    if (stWidth < 64)
        stWidth = 64;
    if (stHeight < 64)
        stHeight = 64;

    // Handle the case the width would not be dividable by the scale.
    if (stWidth % outputScale == 1)
        stWidth -= 1;
    if (stHeight % outputScale == 1)
        stHeight -= 1;

    xWidth = stWidth;
    xHeight = stHeight;

    if (fullScreen)
        xdg_toplevel_set_fullscreen(xdgToplevel, NULL);

    /* Commit to trigger initial configure */
    wl_surface_commit(wlSurface);
    wl_display_roundtrip(wlDisplay);

    /* Initialize cursor */
    cursorTheme = wl_cursor_theme_load(NULL, 24, wlShm);
    cursorSurface = wl_compositor_create_surface(wlCompositor);

    /* Set default cursor */
    if (cursorTheme) {
        struct wl_cursor *defaultCursor =
            wl_cursor_theme_get_cursor(cursorTheme, "left_ptr");
        if (defaultCursor && defaultCursor->image_count > 0) {
            struct wl_cursor_image *image = defaultCursor->images[0];
            struct wl_buffer *buf = wl_cursor_image_get_buffer(image);
            wl_surface_attach(cursorSurface, buf, 0, 0);
            wl_surface_damage(cursorSurface, 0, 0, image->width, image->height);
            wl_surface_commit(cursorSurface);
        }
    }

    /* Set buffer scale for HiDPI */
    wl_surface_set_buffer_scale(wlSurface, outputScale);
    wl_surface_set_buffer_scale(cursorSurface, outputScale);

    /* 4. Register fd with AIO */
    wlFd = wl_display_get_fd(wlDisplay);
    isConnected = 1;
    aioEnable(wlFd, 0, AIO_EXT);
    aioHandle(wlFd, wlHandler, AIO_RX);
}

static void display_winSetName(char *title) {
    if (isConnected && xdgToplevel && title)
        xdg_toplevel_set_title(xdgToplevel, title);
}

static long display_winImageFind(char *imageName, int size) { return 0; }

static void display_winImageNotFound(void) {}

static void display_winExit(void) {
    if (!isConnected)
        return;

    stopKeyRepeat();
    if (repeatTimerFd >= 0) {
        aioDisable(repeatTimerFd);
        close(repeatTimerFd);
        repeatTimerFd = -1;
    }

    if (cursorBuffer) {
        wl_buffer_destroy(cursorBuffer);
        cursorBuffer = NULL;
    }
    if (cursorSurface) {
        wl_surface_destroy(cursorSurface);
        cursorSurface = NULL;
    }
    if (cursorTheme) {
        wl_cursor_theme_destroy(cursorTheme);
        cursorTheme = NULL;
    }

    if (wlBuffer) {
        wl_buffer_destroy(wlBuffer);
        wlBuffer = NULL;
    }
    if (wlShmPool) {
        wl_shm_pool_destroy(wlShmPool);
        wlShmPool = NULL;
    }
    if (shmData) {
        munmap(shmData, shmSize);
        shmData = NULL;
    }
    if (shmFd >= 0) {
        close(shmFd);
        shmFd = -1;
    }

    if (wlPointer) {
        wl_pointer_release(wlPointer);
        wlPointer = NULL;
    }
    if (wlKeyboard) {
        wl_keyboard_release(wlKeyboard);
        wlKeyboard = NULL;
    }

    if (wlDataSource) {
        wl_data_source_destroy(wlDataSource);
        wlDataSource = NULL;
    }
    if (wlDataDevice) {
        wl_data_device_release(wlDataDevice);
        wlDataDevice = NULL;
    }

    if (xdgToplevel) {
        xdg_toplevel_destroy(xdgToplevel);
        xdgToplevel = NULL;
    }
    if (xdgSurface) {
        xdg_surface_destroy(xdgSurface);
        xdgSurface = NULL;
    }
    if (wlSurface) {
        wl_surface_destroy(wlSurface);
        wlSurface = NULL;
    }

    if (xkbState) {
        xkb_state_unref(xkbState);
        xkbState = NULL;
    }
    if (xkbKeymap) {
        xkb_keymap_unref(xkbKeymap);
        xkbKeymap = NULL;
    }
    if (xkbContext) {
        xkb_context_unref(xkbContext);
        xkbContext = NULL;
    }

    if (wlFd >= 0) {
        aioDisable(wlFd);
        wlFd = -1;
    }
    wl_display_disconnect(wlDisplay);
    wlDisplay = NULL;
    isConnected = 0;

    if (clipboardData) {
        free(clipboardData);
        clipboardData = NULL;
    }
}

/* --- Display primitives --- */

static sqInt display_ioFormPrint(sqInt bitsAddr, sqInt width, sqInt height,
                                 sqInt depth, double hScale, double vScale,
                                 sqInt landscapeFlag) {
    (void)bitsAddr;
    (void)width;
    (void)height;
    (void)depth;
    (void)hScale;
    (void)vScale;
    (void)landscapeFlag;
    return 0;
}

static sqInt display_ioBeep(void) {
    /* Wayland has no built-in beep; could use libcanberra */
    return 0;
}

static sqInt display_ioRelinquishProcessorForMicroseconds(sqInt microSeconds) {
    aioSleepForUsecs(microSeconds);
    return 0;
}

static sqInt display_ioProcessEvents(void) {
    if (isConnected) {
        wl_display_dispatch_pending(wlDisplay);
        wl_display_flush(wlDisplay);
    }
    aioPoll(0);
    return 0;
}

static double display_ioScreenScaleFactor(void) {
    if (headless || !isConnected)
        return nan("MISS");

    if (sqUseEnvironmentScale())
        return sqEnvironmentScale();

    return (double)outputScale;
}

static sqInt display_ioScreenDepth(void) { return 32; }

static sqInt display_ioScreenSize(void) {
    int winSize = getSavedWindowSize();
    if (headless || !isConnected)
        return winSize ? winSize : ((64 << 16) | 64);
    return (stWidth << 16) | (stHeight & 0xFFFF);
}

static sqInt display_ioSetCursorWithMask(sqInt cursorBitsIndex,
                                         sqInt cursorMaskIndex, sqInt offsetX,
                                         sqInt offsetY) {
    if (!isConnected || !cursorSurface || !wlPointer)
        return 0;

    unsigned int *bits = (unsigned int *)pointerForOop(cursorBitsIndex);
    unsigned int *mask =
        cursorMaskIndex ? (unsigned int *)pointerForOop(cursorMaskIndex) : bits;

    int size = 16 * 16 * 4;
    int fd = create_shm_file(size);
    if (fd < 0)
        return 0;
    uint32_t *data =
        mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (data == MAP_FAILED) {
        close(fd);
        return 0;
    }

    for (int y = 0; y < 16; y++) {
        for (int x = 0; x < 16; x++) {
            int bit = 31 - x;
            int hasMask = (mask[y] >> bit) & 1;
            int hasBit = (bits[y] >> bit) & 1;
            if (hasMask)
                data[y * 16 + x] = hasBit ? 0xFF000000 : 0xFFFFFFFF;
            else
                data[y * 16 + x] = 0x00000000;
        }
    }

    struct wl_shm_pool *pool = wl_shm_create_pool(wlShm, fd, size);
    struct wl_buffer *buf =
        wl_shm_pool_create_buffer(pool, 0, 16, 16, 64, WL_SHM_FORMAT_ARGB8888);
    wl_shm_pool_destroy(pool);
    munmap(data, size);
    close(fd);

    /* Destroy previous custom cursor buffer */
    if (cursorBuffer)
        wl_buffer_destroy(cursorBuffer);
    cursorBuffer = buf;

    wl_surface_attach(cursorSurface, buf, 0, 0);
    wl_surface_damage(cursorSurface, 0, 0, 16, 16);
    wl_surface_commit(cursorSurface);
    wl_pointer_set_cursor(wlPointer, pointerSerial, cursorSurface, -offsetX,
                          -offsetY);
    return 0;
}

static sqInt display_ioSetCursorARGB(sqInt cursorBitsIndex, sqInt extentX,
                                     sqInt extentY, sqInt offsetX,
                                     sqInt offsetY) {
    if (!isConnected || !cursorSurface || !wlPointer)
        return 0;

    uint32_t *cursorBits = (uint32_t *)pointerForOop(cursorBitsIndex);
    int stride = extentX * 4;
    int size = stride * extentY;
    int fd = create_shm_file(size);
    if (fd < 0)
        return 0;

    void *data = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (data == MAP_FAILED) {
        close(fd);
        return 0;
    }
    memcpy(data, cursorBits, size);

    struct wl_shm_pool *pool = wl_shm_create_pool(wlShm, fd, size);
    struct wl_buffer *buf = wl_shm_pool_create_buffer(
        pool, 0, extentX, extentY, stride, WL_SHM_FORMAT_ARGB8888);
    wl_shm_pool_destroy(pool);
    munmap(data, size);
    close(fd);

    if (cursorBuffer)
        wl_buffer_destroy(cursorBuffer);
    cursorBuffer = buf;

    wl_surface_attach(cursorSurface, buf, 0, 0);
    wl_surface_damage(cursorSurface, 0, 0, extentX, extentY);
    wl_surface_commit(cursorSurface);
    wl_pointer_set_cursor(wlPointer, pointerSerial, cursorSurface, -offsetX,
                          -offsetY);
    return 0;
}

static sqInt display_ioSetFullScreen(sqInt fullScreenFlag) {
    if (!isConnected || !xdgToplevel)
        return 0;
    fullScreen = fullScreenFlag;
    if (fullScreenFlag)
        xdg_toplevel_set_fullscreen(xdgToplevel, NULL);
    else
        xdg_toplevel_unset_fullscreen(xdgToplevel);
    setFullScreenFlag(fullScreen);
    return 1;
}

static sqInt display_ioForceDisplayUpdate(void) {
    if (isConnected)
        wl_display_flush(wlDisplay);
    return 0;
}

static sqInt display_ioShowDisplay(sqInt dispBitsIndex, sqInt width,
                                   sqInt height, sqInt depth, sqInt affectedL,
                                   sqInt affectedR, sqInt affectedT,
                                   sqInt affectedB) {
    if (!isConnected || !wlSurface || !windowConfigured)
        return 0;
    if (width < 1 || height < 1)
        return 0;

    /* Clamp affected region */
    if (affectedL > width)
        affectedL = width;
    if (affectedR > width)
        affectedR = width;
    if (affectedT > height)
        affectedT = height;
    if (affectedB > height)
        affectedB = height;
    if (affectedL >= affectedR || affectedT >= affectedB)
        return 0;

    /* Handle resize from compositor */
    if (stWidth != xWidth || stHeight != xHeight) {
        stWidth = xWidth;
        stHeight = xHeight;
        setSavedWindowSize((stWidth << 16) | (stHeight & 0xFFFF));
        recordWindowEvent(WindowEventMetricChange, 0, 0, stWidth, stHeight, 1);
    }

    /* Ensure shared memory buffer */
    if (!ensureBuffer(width, height))
        return 0;

    char *dispBits = pointerForOop(dispBitsIndex);

    if (depth == 32) {
        /* Squeak 32bpp: 0x00RRGGBB on LE matches XRGB8888 */
        for (int y = affectedT; y < affectedB; y++) {
            uint32_t *src = (uint32_t *)dispBits + y * width + affectedL;
            uint32_t *dst = (uint32_t *)shmData + y * width + affectedL;
            memcpy(dst, src, (affectedR - affectedL) * 4);
        }
    } else {
        /* For other depths, only depth 32 is supported initially.
         * Modern Squeak images default to 32bpp. */
        fprintf(stderr, "vm-display-Wayland: depth %ld not yet supported\n",
                (long)depth);
        return 0;
    }

    /* Attach buffer and damage the affected region */
    wl_surface_attach(wlSurface, wlBuffer, 0, 0);
    wl_surface_damage_buffer(wlSurface, affectedL, affectedT,
                             affectedR - affectedL, affectedB - affectedT);
    wl_surface_commit(wlSurface);
    wl_display_flush(wlDisplay);
    return 0;
}

static sqInt display_ioHasDisplayDepth(sqInt i) {
    return (i == 32 || i == 16 || i == 8 || i == 4 || i == 2 || i == 1);
}

static sqInt display_ioSetDisplayMode(sqInt w, sqInt h, sqInt d,
                                      sqInt fullscreenFlag) {
    setSavedWindowSize((w << 16) | (h & 0xFFFF));
    setFullScreenFlag(fullscreenFlag);
    return 1;
}

/* --- Clipboard --- */

static sqInt display_clipboardWriteFromAt(sqInt count, sqInt byteArrayIndex,
                                          sqInt startIndex) {
    if (!isConnected || !wlDataDeviceManager)
        return 0;

    char *data = pointerForOop(byteArrayIndex) + startIndex;

    if (clipboardData)
        free(clipboardData);
    clipboardData = malloc(count + 1);
    memcpy(clipboardData, data, count);
    clipboardData[count] = '\0';
    clipboardDataSize = count;

    if (wlDataSource)
        wl_data_source_destroy(wlDataSource);
    wlDataSource =
        wl_data_device_manager_create_data_source(wlDataDeviceManager);
    wl_data_source_offer(wlDataSource, "text/plain;charset=utf-8");
    wl_data_source_offer(wlDataSource, "UTF8_STRING");
    wl_data_source_add_listener(wlDataSource, &data_source_listener, NULL);
    wl_data_device_set_selection(wlDataDevice, wlDataSource, pointerSerial);
    return 0;
}

static sqInt display_clipboardSize(void) {
    if (!isConnected || !currentDataOffer)
        return 0;

    int fds[2];
    if (pipe(fds) < 0)
        return 0;
    wl_data_offer_receive(currentDataOffer, "text/plain;charset=utf-8", fds[1]);
    close(fds[1]);
    wl_display_roundtrip(wlDisplay);

    if (clipboardData) {
        free(clipboardData);
        clipboardData = NULL;
    }
    size_t total = 0, capacity = 4096;
    clipboardData = malloc(capacity);
    ssize_t n;
    while ((n = read(fds[0], clipboardData + total, capacity - total)) > 0) {
        total += n;
        if (total >= capacity) {
            capacity *= 2;
            clipboardData = realloc(clipboardData, capacity);
        }
    }
    close(fds[0]);
    clipboardDataSize = total;
    return clipboardDataSize;
}

static sqInt display_clipboardSizeWithType(char *typeName, int nTypeName) {
    if (!isConnected || !currentDataOffer)
        return 0;

    char mime[256];
    int len = (nTypeName < 255) ? nTypeName : 255;
    memcpy(mime, typeName, len);
    mime[len] = '\0';

    int fds[2];
    if (pipe(fds) < 0)
        return 0;
    wl_data_offer_receive(currentDataOffer, mime, fds[1]);
    close(fds[1]);
    wl_display_roundtrip(wlDisplay);

    if (clipboardData) {
        free(clipboardData);
        clipboardData = NULL;
    }
    size_t total = 0, capacity = 4096;
    clipboardData = malloc(capacity);
    ssize_t n;
    while ((n = read(fds[0], clipboardData + total, capacity - total)) > 0) {
        total += n;
        if (total >= capacity) {
            capacity *= 2;
            clipboardData = realloc(clipboardData, capacity);
        }
    }
    close(fds[0]);
    clipboardDataSize = total;
    return clipboardDataSize;
}

/* Transfer the wayland selection offer into the given byte array.
 * Assumes display_clipboardSize or display_clipboardSizeWithType called first.
 */
static sqInt display_clipboardReadIntoAt(sqInt count, sqInt byteArrayIndex,
                                         sqInt startIndex) {
    if (!clipboardData)
        return 0;
    int n = (count < clipboardDataSize) ? count : clipboardDataSize;
    memcpy(pointerForOop(byteArrayIndex) + startIndex, clipboardData, n);
    return n;
}

static char **display_clipboardGetTypeNames(void) {
    return NULL; /* TODO: track MIME types from data offer */
}

static void display_clipboardWriteWithType(char *data, size_t nData,
                                           char *typeName, size_t nTypeName,
                                           int isDnd, int isClaiming) {
    if (!isConnected || !wlDataDeviceManager)
        return;

    if (clipboardData)
        free(clipboardData);
    clipboardData = malloc(nData + 1);
    memcpy(clipboardData, data, nData);
    clipboardData[nData] = '\0';
    clipboardDataSize = nData;

    if (!isClaiming)
        return;

    if (wlDataSource)
        wl_data_source_destroy(wlDataSource);
    wlDataSource =
        wl_data_device_manager_create_data_source(wlDataDeviceManager);
    wl_data_source_offer(wlDataSource, "text/plain;charset=utf-8");
    wl_data_source_offer(wlDataSource, "UTF8_STRING");
    if (nTypeName > 0) {
        char mime[256];
        int len = (nTypeName < 255) ? (int)nTypeName : 255;
        memcpy(mime, typeName, len);
        mime[len] = '\0';
        wl_data_source_offer(wlDataSource, mime);
    }
    wl_data_source_add_listener(wlDataSource, &data_source_listener, NULL);
    wl_data_device_set_selection(wlDataDevice, wlDataSource, pointerSerial);
}

/* --- DnD out --- */

static sqInt display_dndOutStart(char *types, int ntypes) { return 0; }
static void display_dndOutSend(char *bytes, int nbytes) { return; }
static sqInt display_dndOutAcceptedType(char *buf, int nbuf) { return 0; }
static sqInt display_dndReceived(char *fileName) { return 0; }

/* --- OpenGL (stubs — Phase 7) --- */

static void *display_ioGetDisplay(void) { return (void *)wlDisplay; }
static void *display_ioGetWindow(void) { return (void *)wlSurface; }

static sqInt display_ioGLinitialise(void) { return 0; }

static sqInt display_ioGLcreateRenderer(glRenderer *r, sqInt x, sqInt y,
                                        sqInt w, sqInt h, sqInt flags) {
    (void)r;
    (void)x;
    (void)y;
    (void)w;
    (void)h;
    (void)flags;
    return 0;
}

static sqInt display_ioGLmakeCurrentRenderer(glRenderer *r) {
    (void)r;
    return 0;
}

static void display_ioGLdestroyRenderer(glRenderer *r) { (void)r; }
static void display_ioGLswapBuffers(glRenderer *r) { (void)r; }

static void display_ioGLsetBufferRect(glRenderer *r, sqInt x, sqInt y, sqInt w,
                                      sqInt h) {
    (void)r;
    (void)x;
    (void)y;
    (void)w;
    (void)h;
}

/* --- Browser plugin (obsolete, always fail) --- */

static sqInt display_primitivePluginBrowserReady(void) {
    return primitiveFail();
}
static sqInt display_primitivePluginRequestURLStream(void) {
    return primitiveFail();
}
static sqInt display_primitivePluginRequestURL(void) { return primitiveFail(); }
static sqInt display_primitivePluginPostURL(void) { return primitiveFail(); }
static sqInt display_primitivePluginRequestFileHandle(void) {
    return primitiveFail();
}
static sqInt display_primitivePluginDestroyRequest(void) {
    return primitiveFail();
}
static sqInt display_primitivePluginRequestState(void) {
    return primitiveFail();
}

/* --- Host window support --- */

static long display_hostWindowClose(long index) {
    (void)index;
    return 0;
}

static long display_hostWindowCreate(long w, long h, long x, long y, char *list,
                                     long attributeListLength) {
    (void)w;
    (void)h;
    (void)x;
    (void)y;
    (void)list;
    (void)attributeListLength;
    return 0;
}

static long display_hostWindowShowDisplay(unsigned char *dispBitsIndex,
                                          long width, long height, long depth,
                                          long affectedL, long affectedR,
                                          long affectedT, long affectedB,
                                          sqIntptr_t windowIndex) {
    (void)dispBitsIndex;
    (void)width;
    (void)height;
    (void)depth;
    (void)affectedL;
    (void)affectedR;
    (void)affectedT;
    (void)affectedB;
    (void)windowIndex;
    return 0;
}

static long display_hostWindowGetSize(long windowIndex) {
    return (windowIndex == 1) ? ((stWidth << 16) | (stHeight & 0xFFFF)) : -1;
}

static long display_hostWindowSetSize(long windowIndex, long w, long h) {
    (void)windowIndex;
    (void)w;
    (void)h;
    return -1; /* Wayland: can't resize from client */
}

static long display_hostWindowGetPosition(long windowIndex) {
    (void)windowIndex;
    return -1; /* Wayland: position not exposed to clients */
}

static long display_hostWindowSetPosition(long windowIndex, long x, long y) {
    (void)windowIndex;
    (void)x;
    (void)y;
    return -1;
}

static long display_hostWindowSetTitle(long windowIndex, char *newTitle,
                                       long sizeOfTitle) {
    if (windowIndex == 1 && xdgToplevel && newTitle) {
        char buf[sizeOfTitle + 1];
        memcpy(buf, newTitle, sizeOfTitle);
        buf[sizeOfTitle] = '\0';
        xdg_toplevel_set_title(xdgToplevel, buf);
        return 0;
    }
    return -1;
}

static long display_hostWindowCloseAll(void) { return 0; }

/* --- Screen work area --- */

static long display_ioPositionOfScreenWorkArea(long windowIndex) {
    (void)windowIndex;
    return (0 << 16) | 0;
}

static long display_ioSizeOfScreenWorkArea(long windowIndex) {
    (void)windowIndex;
    if (scrW > 0 && scrH > 0)
        return (scrW << 16) | (scrH & 0xFFFF);
    return (stWidth << 16) | (stHeight & 0xFFFF);
}

static long display_ioSetCursorPositionXY(long x, long y) {
    (void)x;
    (void)y;
    return -1; /* Wayland: not allowed */
}

static void *display_ioGetWindowHandle(void) { return (void *)wlSurface; }

static long display_ioPositionOfNativeDisplay(void *windowHandle) {
    (void)windowHandle;
    return -1;
}

static long display_ioSizeOfNativeDisplay(void *windowHandle) {
    (void)windowHandle;
    if (scrW > 0 && scrH > 0)
        return (scrW << 16) | (scrH & 0xFFFF);
    return -1;
}

static long display_ioPositionOfNativeWindow(void *windowHandle) {
    (void)windowHandle;
    return -1;
}

static long display_ioSizeOfNativeWindow(void *windowHandle) {
    (void)windowHandle;
    if (isConnected)
        return (stWidth << 16) | (stHeight & 0xFFFF);
    return -1;
}

static sqInt display_ioScreenRectangles(void) { return 0; }

/* ========================================================================= */
/* Module registration                                                        */
/* ========================================================================= */

SqDisplayDefine(Wayland);

static void display_printUsage(void) {
    printf("\nWayland <option>s:\n");
    option("  " VMOPTION(
        "headless") "             run in headless (no window) mode\n");
    option("  " VMOPTION("fullscreen") "           occupy the entire screen\n");
    option("  " VMOPTION(
        "notitle") "              (no-op: Wayland manages decorations)\n");
    option("  " VMOPTION("swapbtn") "              swap yellow (middle) and "
                                    "blue (right) buttons\n");
}

static void display_printUsageNotes(void) {}

static void display_parseEnvironment(void) {
    char *ev;
    if ((ev = getenv("SQUEAK_FULLSCREEN")) && *ev)
        fullScreen = 1;
    if ((ev = getenv("SQUEAK_SWAPBTN")) && *ev)
        swapBtn = 1;
}

static int display_parseArgument(int argc, char **argv) {
    if (!strcmp(argv[0], VMOPTION("headless"))) {
        headless = 1;
        return 1;
    }
    if (!strcmp(argv[0], VMOPTION("fullscreen"))) {
        fullScreen = 1;
        return 1;
    }
    if (!strcmp(argv[0], VMOPTION("notitle"))) {
        noTitle = 1;
        return 1;
    }
    if (!strcmp(argv[0], VMOPTION("swapbtn"))) {
        swapBtn = 1;
        return 1;
    }
    return 0;
}

static void *display_makeInterface(void) { return &display_Wayland_itf; }

SqModuleDefine(display, Wayland);
