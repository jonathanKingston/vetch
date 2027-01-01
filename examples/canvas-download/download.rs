#![forbid(unsafe_code)]

use js_dom::canvas_download::download_png;
use js_dom::canvas_download_runtime::{on_save, set_status};

pub fn mount() {
    if !on_save("print", 1) || !on_save("glitch", 2) {
        set_status("status", "Missing button");
    }
}

pub fn save(token: u32) {
    set_status("status", "Encoding");
    if token == 1 {
        download_png("after", "two-ink-print.png", token);
    } else {
        download_png("rendered", "vetch-glitch-42.png", token);
    }
}

pub fn dispatched(token: u32, ok: bool) {
    if !ok {
        set_status("status", "Export failed");
    } else if token == 1 {
        set_status("status", "Print requested");
    } else {
        set_status("status", "Glitch requested");
    }
}
