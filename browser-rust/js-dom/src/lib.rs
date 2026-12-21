//! Small DOM surface for the Charon LLBC JavaScript backend.

#[cfg(feature = "tab-audio-host")]
include!("web_media_profile.rs");

#[cfg(feature = "pointer-events-host")]
include!("web_pointer_profile.rs");

#[cfg(feature = "file-read-host")]
include!("web_file_profile.rs");

#[cfg(feature = "audio-buffer-host")]
include!("audio_buffer_profile.rs");

#[cfg(feature = "canvas-pixels-host")]
include!("canvas_pixels_profile.rs");

#[cfg(feature = "canvas-download-host")]
include!("canvas_download_profile.rs");

/// A node handle valid within the current browser callback.
pub struct Element {
    raw: u32,
}

/// A browser event scoped to its listener callback.
pub struct Event {
    raw: u32,
}

/// A mouse event, from `Event::dyn_ref_mouse_event`. It shares the event's
/// handle, so it is scoped to the same listener callback.
pub struct MouseEvent {
    raw: u32,
}

/// A keyboard event, from `Event::dyn_ref_keyboard_event`. It shares the
/// event's handle, so it is scoped to the same listener callback.
pub struct KeyboardEvent {
    raw: u32,
}

/// An input event, from `Event::dyn_ref_input_event`. It shares the event's
/// handle, so it is scoped to the same listener callback.
pub struct InputEvent {
    raw: u32,
}

/// A focus event, from `Event::dyn_ref_focus_event`.
pub struct FocusEvent {
    raw: u32,
}

/// A form submission event, from `Event::dyn_ref_submit_event`.
pub struct SubmitEvent {
    raw: u32,
}

/// The DOMException a throwing member reported, such as `SyntaxError` for an
/// invalid selector. Other JavaScript errors are not caught.
pub struct DomError {
    pub name: String,
}

/// A live `DOMTokenList`, such as an element's `class_list()`, valid within the
/// current browser callback.
pub struct DomTokenList {
    raw: u32,
}

/// A `Storage` area such as `local_storage()`, valid within the current browser
/// callback.
pub struct Storage {
    raw: u32,
}

/// A static `NodeList`, such as the one `query_selector_all` returns, valid
/// within the current browser callback. Read it by index with `item` or `get`.
pub struct NodeList {
    raw: u32,
}

/// A live `HTMLCollection`, such as an element's `children()`, valid within
/// the current browser callback. Read it by index with `item` or
/// `get_with_index`.
pub struct HtmlCollection {
    raw: u32,
}

/// A `DOMRect`, such as an element's `get_bounding_client_rect()`, valid
/// within the current browser callback.
pub struct DomRect {
    raw: u32,
}

/// A JavaScript function that calls a Rust handler, as web-sys passes
/// `&js_sys::Function`. Make one with the functions that [`callbacks!`]
/// defines. It stays valid until the application stops.
pub struct Function {
    raw: u32,
}

/// An element's inline `CSSStyleDeclaration`, from `Element::style`, valid
/// within the current browser callback.
pub struct CssStyleDeclaration {
    raw: u32,
}

/// A canvas's 2D drawing context, from `Element::get_context("2d")`, valid
/// within the current browser callback.
pub struct CanvasRenderingContext2d {
    raw: u32,
}

/// An element's `dataset`, valid within the current browser callback.
pub struct DomStringMap {
    raw: u32,
}

/// The window's `Performance`, from `Window::performance`, valid within the
/// current browser callback.
pub struct Performance {
    raw: u32,
}

/// The browser window, as web-sys's `Window`.
pub struct Window {
    raw: u32,
}

/// The window. Like web-sys, it is optional, but a page always has one.
pub fn window() -> Option<Window> {
    Some(Window { raw: 0 })
}

/// Define the callback constructors for an application whose state is
/// `$state`, the type its `mount` export returns.
///
/// A handler is a named `fn`, not a capturing closure. The host calls it with
/// the application state, so it can change that state as a closure over
/// `Rc<RefCell<State>>` would under web-sys:
///
/// ```ignore
/// js_dom::callbacks!(App);
///
/// fn on_click(app: &mut App, event: Event) { /* ... */ }
///
/// let listener = event_function(on_click);
/// root.add_event_listener_with_callback("click", &listener)?;
/// ```
///
/// Each handler has one `Function` for the life of the application, so
/// asking again for the same handler returns the same function.
#[macro_export]
macro_rules! callbacks {
    ($state:ty) => {
        unsafe extern "Rust" {
            safe fn dom_event_function(handler: fn(&mut $state, $crate::Event))
            -> $crate::Function;
            safe fn dom_timer_function(handler: fn(&mut $state)) -> $crate::Function;
            safe fn dom_fetch_function(
                handler: fn(&mut $state, Result<String, $crate::DomError>),
            ) -> $crate::Function;
        }

        /// A function for event listeners that calls `handler` with the event.
        #[allow(dead_code)]
        fn event_function(handler: fn(&mut $state, $crate::Event)) -> $crate::Function {
            dom_event_function(handler)
        }

        /// A function for `set_timeout` and `request_animation_frame` that
        /// calls `handler`.
        #[allow(dead_code)]
        fn timer_function(handler: fn(&mut $state)) -> $crate::Function {
            dom_timer_function(handler)
        }

        /// A function for `Window::fetch_text_with_str` that calls `handler`
        /// with the response body, or the error that stopped the request.
        #[allow(dead_code)]
        fn fetch_function(
            handler: fn(&mut $state, Result<String, $crate::DomError>),
        ) -> $crate::Function {
            dom_fetch_function(handler)
        }
    };
}

fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}

fn optional_mouse_event(raw: u32) -> Option<MouseEvent> {
    if raw == 0 {
        None
    } else {
        Some(MouseEvent { raw })
    }
}

fn optional_storage(raw: u32) -> Option<Storage> {
    if raw == 0 {
        None
    } else {
        Some(Storage { raw })
    }
}

fn optional_context_2d(raw: u32) -> Option<CanvasRenderingContext2d> {
    if raw == 0 {
        None
    } else {
        Some(CanvasRenderingContext2d { raw })
    }
}

fn optional_performance(raw: u32) -> Option<Performance> {
    if raw == 0 {
        None
    } else {
        Some(Performance { raw })
    }
}

fn optional_input_event(raw: u32) -> Option<InputEvent> {
    if raw == 0 {
        None
    } else {
        Some(InputEvent { raw })
    }
}

fn optional_focus_event(raw: u32) -> Option<FocusEvent> {
    if raw == 0 {
        None
    } else {
        Some(FocusEvent { raw })
    }
}

fn optional_submit_event(raw: u32) -> Option<SubmitEvent> {
    if raw == 0 {
        None
    } else {
        Some(SubmitEvent { raw })
    }
}

fn optional_keyboard_event(raw: u32) -> Option<KeyboardEvent> {
    if raw == 0 {
        None
    } else {
        Some(KeyboardEvent { raw })
    }
}

include!("webidl.rs");
