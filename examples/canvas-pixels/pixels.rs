#![forbid(unsafe_code)]

use js_dom::canvas_pixels::*;

fn check_owned_copy(sample: &ImageData) -> bool {
    // Vec<u8> borrows lower to ordinary arrays inside the emitted module.
    let mut bytes = Vec::new();
    bytes.push(10u8);
    bytes.push(123);
    bytes.push(0);
    bytes.push(255);
    if copy_rgba(sample, &bytes) || !matches_byte(sample, 0, 0) {
        return false;
    }
    bytes.push(17);
    bytes.push(0);
    bytes.push(99);
    bytes.push(0);
    if !copy_rgba(sample, &bytes) {
        return false;
    }
    bytes.push(1);
    !copy_rgba(sample, &bytes)
        && matches_byte(sample, 0, 10)
        && matches_byte(sample, 1, 123)
        && matches_byte(sample, 2, 0)
        && matches_byte(sample, 3, 255)
        && matches_byte(sample, 4, 17)
        && matches_byte(sample, 5, 0)
        && matches_byte(sample, 6, 99)
        && matches_byte(sample, 7, 0)
}

fn check_bounds(context: &Context, sample: &ImageData) -> bool {
    if let Some(invalid) = create_image_data(context, 0, 1) {
        release_image(invalid);
        return false;
    }
    if let Some(invalid) = get_image_data(context, 1, 4097) {
        release_image(invalid);
        return false;
    }
    if !set_rgba_word(sample, 4, 0x12345678)
        || !matches_byte(sample, 4, 0x12)
        || !matches_byte(sample, 7, 0x78)
        || set_rgba_word(sample, 2, 0)
        || set_rgba_word(sample, 0xfffffffc, 0)
    {
        return false;
    }
    let Some(word) = rgba_word(sample, 4) else {
        return false;
    };
    if word != 0x12345678 {
        return false;
    }
    if let Some(_) = rgba_word(sample, 8) {
        return false;
    }
    if let Some(_) = channel(sample, 8) {
        return false;
    }
    !set_rgba(sample, 1, 0.0, 0.0, 0.0, 0.0) && !set_rgba(sample, 8, 0.0, 0.0, 0.0, 0.0)
}

fn matches_byte(image: &ImageData, offset: u32, expected: u32) -> bool {
    let Some(value) = channel(image, offset) else {
        return false;
    };
    value == expected
}

fn check_print(after: &Context) -> bool {
    let Some(image) = get_image_data(after, 2, 1) else {
        return false;
    };
    let correct = matches_byte(&image, 0, 37)
        && matches_byte(&image, 1, 67)
        && matches_byte(&image, 2, 60)
        && matches_byte(&image, 3, 255)
        && matches_byte(&image, 4, 248)
        && matches_byte(&image, 5, 239)
        && matches_byte(&image, 6, 217)
        && matches_byte(&image, 7, 255);
    release_image(image);
    correct
}

fn print_pair(source: &ImageData, output: &ImageData) -> bool {
    if byte_length(source) != 8 || byte_length(output) != 8 {
        return false;
    }
    // Native clamping and half-to-even rounding on both sides of a tie.
    if !matches_byte(source, 0, 255)
        || !matches_byte(source, 1, 0)
        || !matches_byte(source, 2, 6)
        || !matches_byte(source, 4, 8)
    {
        return false;
    }
    let mut i = 0;
    while i < 8 {
        let Some(r) = channel(source, i) else {
            return false;
        };
        let Some(g) = channel(source, i + 1) else {
            return false;
        };
        let Some(b) = channel(source, i + 2) else {
            return false;
        };
        let luma = (54 * r + 183 * g + 19 * b + 128) >> 8;
        let written = if luma < 128 {
            set_rgba(output, i, 37.0, 67.0, 60.0, 255.0)
        } else {
            set_rgba(output, i, 248.0, 239.0, 217.0, 255.0)
        };
        if !written {
            return false;
        }
        i += 4;
    }
    true
}

fn render(before: &Context, after: &Context) -> bool {
    let Some(sample) = create_image_data(before, 2, 1) else {
        return false;
    };
    let seeded = check_owned_copy(&sample)
        && check_bounds(before, &sample)
        && set_rgba(&sample, 0, 300.0, -5.0, 6.5, 255.0)
        && set_rgba(&sample, 4, 7.5, 255.0, 0.0, 255.0)
        && put_image_data(before, &sample);
    release_image(sample);
    if !seeded {
        return false;
    }
    let Some(source) = get_image_data(before, 2, 1) else {
        return false;
    };
    let Some(output) = create_image_data(after, 2, 1) else {
        release_image(source);
        return false;
    };
    let printed = print_pair(&source, &output) && put_image_data(after, &output);
    release_image(output);
    release_image(source);
    printed && check_print(after)
}

fn run() -> bool {
    let Some(before) = context("before") else {
        return false;
    };
    let Some(after) = context("after") else {
        release_context(before);
        return false;
    };
    let printed = render(&before, &after);
    release_context(after);
    release_context(before);
    printed
}

pub fn mount() {
    if run() {
        set_status("status", "Printed");
    } else {
        set_status("status", "Could not render");
    }
}
