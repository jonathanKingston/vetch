//! Keep state in `data-*` attributes through `Element::dataset()`: `#box`'s
//! `data-color` is copied to `data-shown`, `data-stale` is deleted, and an
//! invalid name such as `a-b` is refused with SyntaxError.
use js_dom::{self as dom, DomStringMap, Element};

pub struct App {
    mounted: bool,
}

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
fn update(data: &DomStringMap) -> &'static str {
    match data.get("color") {
        Some(color) => match data.set("shown", color.as_str()) {
            Ok(()) => {}
            Err(_) => return "set failed",
        },
        None => return "no color",
    }
    data.delete("stale");
    match data.get("stale") {
        Some(_) => return "stale kept",
        None => {}
    }
    // `constructor` is on the prototype, not a data attribute.
    match data.get("constructor") {
        Some(_) => return "prototype leaked",
        None => {}
    }
    match data.set("a-b", "x") {
        Ok(()) => "invalid name accepted",
        Err(error) => {
            if dom::text_eq(error.name.as_str(), "SyntaxError") {
                "updated, invalid name refused"
            } else {
                "unexpected error"
            }
        }
    }
}

#[expect(
    clippy::single_match,
    reason = "the emitter needs exhaustive matches, so no `if let`"
)]
pub fn mount() -> App {
    match find("#box") {
        Some(element) => {
            let status = update(&element.dataset());
            match find("#status") {
                Some(target) => target.set_text_content(status),
                None => {}
            }
        }
        None => {}
    }
    App { mounted: true }
}

pub fn unmount(app: &mut App) {
    app.mounted = false;
}
