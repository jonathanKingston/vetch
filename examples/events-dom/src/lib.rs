//! Narrow listener events to InputEvent, FocusEvent and SubmitEvent. Each
//! handler writes what it read into an output element: input data and type,
//! the element focus moved from, and the button that submitted `#form`
//! (whose default is prevented).
use js_dom::{self as dom, Element, Event, Function};

pub struct App {
    events: u32,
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

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn show(selector: &str, text: &str) {
    match find(selector) {
        Some(output) => output.set_text_content(text),
        None => {}
    }
}

/// Show the element's id, or `-` for none.
fn show_label(selector: &str, element: Option<Element>) {
    match element {
        Some(element) => show(selector, element.id().as_str()),
        None => show(selector, "-"),
    }
}

fn on_input(app: &mut App, event: Event) {
    app.events += 1;
    match event.dyn_ref_input_event() {
        Some(input) => {
            show("#input-type", input.input_type().as_str());
            match input.data() {
                Some(data) => show("#input-data", data.as_str()),
                None => show("#input-data", "-"),
            }
            if input.is_composing() {
                show("#composing", "yes");
            } else {
                show("#composing", "no");
            }
        }
        None => show("#input-type", "not input"),
    }
}

fn on_focus(app: &mut App, event: Event) {
    app.events += 1;
    match event.dyn_ref_focus_event() {
        Some(focus) => show_label("#focus-from", focus.related_target()),
        None => show("#focus-from", "not focus"),
    }
    // A FocusEvent is not an InputEvent.
    match event.dyn_ref_input_event() {
        Some(_) => show("#focus-input", "yes"),
        None => show("#focus-input", "no"),
    }
}

fn on_submit(app: &mut App, event: Event) {
    app.events += 1;
    event.prevent_default();
    match event.dyn_ref_submit_event() {
        Some(submit) => show_label("#submitter", submit.submitter()),
        None => show("#submitter", "not submit"),
    }
}

fn listen(selector: &str, kind: &str, listener: &Function) {
    match find(selector) {
        Some(element) => match element.add_event_listener_with_callback(kind, listener) {
            Ok(()) => {}
            Err(_) => show("#listen", "failed"),
        },
        None => show("#listen", "missing"),
    }
}

pub fn mount() -> App {
    listen("#name", "input", &event_function(on_input));
    listen("#second", "focus", &event_function(on_focus));
    listen("#form", "submit", &event_function(on_submit));
    App { events: 0 }
}

pub fn unmount(app: &mut App) {
    app.events = 0;
}
