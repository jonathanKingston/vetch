#![forbid(unsafe_code)]

use js_dom::canvas_download::download_png;
use js_dom::canvas_download_runtime::on_save;
use js_dom::canvas_pixels::*;

// Dither owns a visible output canvas. Glitch can display its original
// while the exported frame still contains the processed result.
pub fn mount() {
    if let Some(input) = context("before") {
        release_context(input);
        on_save("save", 1);
    }
}

pub fn save(token: u32) {
    download_png("after", "two-ink-print.png", token);
}

pub fn dispatched(token: u32, ok: bool) {
    if !ok && token == 2 {
        set_status("status", "Could not save the PNG.");
    }
}

pub fn read_luma(w: u32, h: u32) -> Vec<u8> {
    let mut luma = Vec::new();
    if w > 384 || h > 384 {
        return luma;
    }
    let Some(input) = context("before") else {
        return luma;
    };
    let frame = get_image_data(&input, w, h);
    release_context(input);
    if let Some(image) = frame {
        let mut i = 0;
        while i < w * h * 4 {
            let Some(pixel) = rgba_word(&image, i) else {
                break;
            };
            let r = pixel >> 24;
            let g = (pixel >> 16) & 255;
            let b = (pixel >> 8) & 255;
            luma.push(((54 * r + 183 * g + 19 * b + 128) >> 8) as u8);
            i += 4;
        }
        release_image(image);
    }
    luma
}

fn ink(image: &ImageData, mask: &[u8]) -> bool {
    let mut i = 0;
    while i < mask.len() {
        let offset = (i as u32) * 4;
        let color = if mask[i] != 0 { 0x25433cff } else { 0xf8efd9ff };
        if !set_rgba_word(image, offset, color) {
            return false;
        }
        i += 1;
    }
    true
}

fn paint(canvas: &Context, bytes: &[u8], w: u32, h: u32, print: bool) -> bool {
    let Some(output) = create_image_data(canvas, w, h) else {
        return false;
    };
    let ready = if print {
        ink(&output, bytes)
    } else {
        copy_rgba(&output, bytes)
    };
    let ok = ready && put_image_data(canvas, &output);
    release_image(output);
    ok
}

pub fn print_mask(mask: &[u8], w: u32, h: u32) {
    if w > 384 || h > 384 || mask.len() != (w * h) as usize {
        panic!("Invalid mask");
    }
    let Some(after) = context("after") else {
        panic!("Missing canvas");
    };
    let ok = paint(&after, mask, w, h, true);
    release_context(after);
    if !ok {
        panic!("Could not print");
    }
}

fn valid_frame(bytes: &[u8], w: u32, h: u32) -> bool {
    w > 0 && h > 0 && w <= 720 && h <= 720 && bytes.len() == (w * h * 4) as usize
}

pub fn show_glitch(bytes: &[u8], w: u32, h: u32) {
    let Some(canvas) = context("art") else { return };
    let ok = valid_frame(bytes, w, h) && paint(&canvas, bytes, w, h, false);
    release_context(canvas);
    if !ok {
        set_status("status", "Could not render the image.");
    }
}

pub fn export_glitch(bytes: &[u8], w: u32, h: u32, filename: &str) {
    let Some(canvas) = context("export") else {
        dispatched(2, false);
        return;
    };
    if valid_frame(bytes, w, h) && resize(&canvas, w, h) && paint(&canvas, bytes, w, h, false) {
        download_png("export", filename, 2);
    } else {
        dispatched(2, false);
    }
    // toBlob snapshots the bitmap at invocation. Keep no full-size backing
    // store around while the browser encodes or the user edits the next frame.
    resize(&canvas, 1, 1);
    release_context(canvas);
}
