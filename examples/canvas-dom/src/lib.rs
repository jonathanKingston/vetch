//! Draw on `#canvas` with js-dom's 2D context: a red square, a blue disc and
//! a line of text. `#status` reports what happened, including the
//! `IndexSizeError` a negative arc radius raises.
use js_dom::{self as dom, CanvasRenderingContext2d, DomError, Element};

pub struct App {
    frames: u32,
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
fn status(text: &str) {
    match find("#status") {
        Some(status) => status.set_text_content(text),
        None => {}
    }
}

fn draw(context: &CanvasRenderingContext2d) -> Result<(), DomError> {
    context.clear_rect(0.0, 0.0, 100.0, 50.0);
    context.set_fill_style_str("rgb(255, 0, 0)");
    match context.set_transform(2.0, 0.0, 0.0, 2.0, 14.0, 4.0) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    context.fill_rect(0.0, 0.0, 5.0, 5.0);
    match context.reset_transform() {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    context.set_fill_style_str("rgb(0, 0, 255)");
    context.begin_path();
    // `?` on js-dom results is outside the emitter subset, so match instead.
    match context.arc(50.0, 25.0, 10.0, 0.0, 6.5) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    context.fill();
    context.set_line_width(2.0);
    context.set_stroke_style_str("rgb(0, 128, 0)");
    context.begin_path();
    context.move_to(80.0, 0.0);
    context.line_to(80.0, 50.0);
    context.stroke();
    context.set_font("10px sans-serif");
    match context.fill_text("hi", 85.0, 45.0) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    // A negative radius is an IndexSizeError, reported as Err.
    context.arc(0.0, 0.0, -1.0, 0.0, 1.0)
}

fn paint(canvas: &Element) -> &'static str {
    canvas.set_width(100);
    canvas.set_height(50);
    match canvas.get_context("2d") {
        Ok(Some(context)) => match draw(&context) {
            Ok(()) => "drawn",
            Err(error) => {
                if dom::text_eq(error.name.as_str(), "IndexSizeError") {
                    "drawn, negative radius refused"
                } else {
                    "unexpected error"
                }
            }
        },
        Ok(None) => "no 2d context",
        Err(_) => "getContext failed",
    }
}

pub fn mount() -> App {
    match find("#canvas") {
        Some(canvas) => status(paint(&canvas)),
        None => status("no canvas"),
    }
    App { frames: 1 }
}

pub fn unmount(app: &mut App) {
    app.frames = 0;
}
