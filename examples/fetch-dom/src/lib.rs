//! Fetch text with js-dom and show it in `#output` in green, or show the name
//! of the error that stopped the request in red. `#output`'s `data-src` names
//! the resource.
use js_dom::{self as dom, DomError, Element, window};

pub struct App {
    settled: bool,
}

js_dom::callbacks!(App);

/// `#output`, if the page has one.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Result::unwrap_or_default is outside the emitter subset"
)]
fn output() -> Option<Element> {
    match dom::query_selector("#output") {
        Ok(found) => found,
        Err(_) => None,
    }
}

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn show(text: &str) {
    match output() {
        Some(output) => output.set_text_content(text),
        None => {}
    }
}

/// Colour `#output` with its inline style.
#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
fn color(value: &str) {
    match output() {
        Some(output) => match output.style().set_property("color", value) {
            Ok(()) => {}
            Err(_) => {}
        },
        None => {}
    }
}

fn on_text(app: &mut App, result: Result<String, DomError>) {
    app.settled = true;
    match result {
        Ok(text) => {
            show(text.as_str());
            color("green");
        }
        Err(error) => {
            show(error.name.as_str());
            color("red");
        }
    }
}

pub fn mount() -> App {
    let source = match output() {
        Some(output) => output.get_attribute("data-src"),
        None => None,
    };
    // Nested rather than a tuple match, which the emitter does not take yet.
    match source {
        Some(source) => match window() {
            Some(window) => {
                show("loading");
                let callback = fetch_function(on_text);
                window.fetch_text_with_str(source.as_str(), &callback);
            }
            None => show("no window"),
        },
        None => show("no data-src"),
    }
    App { settled: false }
}

/// Stopping first aborts the request, so its callback never runs.
pub fn unmount(app: &mut App) {
    if !app.settled {
        show("stopped");
    }
}
