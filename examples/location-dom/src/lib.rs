//! Read the page's location, set its hash, and show the hash again when
//! `hashchange` fires on the window.
use js_dom::{self as dom, DomError, Element, Event, Function, Location};

pub struct App {
    changes: u32,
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

/// Show a location part, or the DOMException's name.
#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn show(selector: &str, part: Result<String, DomError>) {
    match find(selector) {
        Some(output) => match part {
            Ok(text) => output.set_text_content(text.as_str()),
            Err(error) => output.set_text_content(error.name.as_str()),
        },
        None => {}
    }
}

#[expect(clippy::manual_map, reason = "closures are outside the emitter subset")]
fn location() -> Option<Location> {
    match dom::window() {
        Some(window) => Some(window.location()),
        None => None,
    }
}

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn on_hash_change(app: &mut App, _event: Event) {
    app.changes += 1;
    match location() {
        Some(location) => show("#hash", location.hash()),
        None => {}
    }
}

fn listener() -> Function {
    event_function(on_hash_change)
}

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
pub fn mount() -> App {
    match location() {
        Some(location) => {
            show("#href", location.href());
            show("#path", location.pathname());
            show("#search", location.search());
            match location.set_hash("ready") {
                Ok(()) => {}
                Err(error) => show("#hash", Err(error)),
            }
        }
        None => {}
    }
    match dom::window() {
        Some(window) => match window.add_event_listener_with_callback("hashchange", &listener()) {
            Ok(()) => {}
            Err(error) => show("#hash", Err(error)),
        },
        None => {}
    }
    App { changes: 0 }
}

pub fn unmount(app: &mut App) {
    app.changes = 0;
}
