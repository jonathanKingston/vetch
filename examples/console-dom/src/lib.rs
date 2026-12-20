//! Log to the console and time a click with `performance.now()`. `#status`
//! shows the elapsed milliseconds' sign; the page checks the console lines.
use js_dom::{self as dom, Element, Event, Function, Window, console};

pub struct App {
    started: f64,
    clicks: u32,
}

js_dom::callbacks!(App);

/// The element `selector` names, if the page has one.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Result::unwrap_or_default is outside the emitter subset"
)]
fn find(selector: &str) -> Option<Element> {
    match dom::query_selector(selector) {
        Ok(found) => found,
        Err(_) => None,
    }
}

/// Milliseconds since the time origin, or -1 without a `performance`.
fn now(window: &Window) -> f64 {
    match window.performance() {
        Some(performance) => performance.now(),
        None => -1.0,
    }
}

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn on_click(app: &mut App, _event: Event) {
    app.clicks += 1;
    match dom::window() {
        Some(window) => {
            let elapsed = now(&window) - app.started;
            match find("#status") {
                Some(status) => {
                    if elapsed >= 0.0 {
                        status.set_text_content("timed");
                    } else {
                        status.set_text_content("clock went backwards");
                    }
                }
                None => {}
            }
        }
        None => {}
    }
    console::info_1("clicked");
}

fn listener() -> Function {
    event_function(on_click)
}

pub fn mount() -> App {
    console::log_1("mounted");
    console::warn_1("a warning");
    console::error_1("an error");
    console::debug_1("debugging");
    let started = match dom::window() {
        Some(window) => now(&window),
        None => -1.0,
    };
    match find("#go") {
        Some(button) => match button.add_event_listener_with_callback("click", &listener()) {
            Ok(()) => {}
            Err(_) => console::error_1("listen failed"),
        },
        None => console::error_1("no button"),
    }
    App { started, clicks: 0 }
}

pub fn unmount(app: &mut App) {
    app.clicks = 0;
}
