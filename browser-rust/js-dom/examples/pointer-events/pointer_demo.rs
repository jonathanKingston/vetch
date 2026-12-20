#![forbid(unsafe_code)]

use js_dom::{pointer_capture, pointer_event, pointer_page};

pub fn mount() {
    let board = pointer_page::query_selector("#board");
    if board != 0 {
        pointer_event::on_down(board);
        pointer_event::on_move(board);
        pointer_event::on_up(board);
        pointer_event::on_cancel(board);
        pointer_event::on_lost_capture(board);
    }
}

pub fn on_pointer_down(board: u32, event: u32) {
    let id = pointer_event::pointer_id(event);
    // Save the opaque number only to test that it cannot be used after this callback.
    pointer_page::store(0, event);
    pointer_capture::set_pointer_capture(board, id);
    if pointer_capture::has_pointer_capture(board, id) {
        pointer_page::set_text_content(board, "Captured");
    }
}

pub fn on_pointer_move(board: u32, event: u32) {
    if pointer_event::client_x(event) == 41.5 {
        pointer_page::set_text_content(board, "Fractional coordinate");
    }
}

pub fn on_pointer_up(board: u32, event: u32) {
    let id = pointer_event::pointer_id(event);
    pointer_capture::release_pointer_capture(board, id);
    if !pointer_capture::has_pointer_capture(board, id)
        && pointer_event::pointer_id(pointer_page::load(0)) == 0.0
    {
        pointer_page::set_text_content(board, "Released; previous event expired");
    }
}

pub fn on_pointer_cancel(board: u32, event: u32) {
    on_pointer_up(board, event);
}

pub fn on_lost_pointer_capture(_board: u32, _event: u32) {}
