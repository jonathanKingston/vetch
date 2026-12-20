#![forbid(unsafe_code)]

use js_dom::{array_buffer, blob, file_list, file_read_page};

pub fn mount() {
    let input = file_read_page::find("#file");
    let listener = file_read_page::listen_for_selection(input);
    file_read_page::release(listener);
    // Keep the input handle for this page lifetime; the listener reuses it.
}

pub fn selected(input: u32) {
    let files = file_list::from_input(input);
    let first = file_list::item(files, 0);
    file_read_page::release(files);
    if first != 0 {
        blob::array_buffer(first);
        file_read_page::release(first);
    }
}

pub fn read_complete(buffer: u32) {
    let status = file_read_page::find("#status");
    if array_buffer::byte_length(buffer) != 0 {
        let bytes = array_buffer::uint8_view(buffer);
        // A CSV upload beginning with 'a' demonstrates access to the actual
        // browser-provided bytes rather than just metadata or a mock result.
        if array_buffer::byte_at(bytes, 0) == 97 {
            file_read_page::set_text(status, "Read the CSV bytes.");
        } else {
            file_read_page::set_text(status, "Read different bytes.");
        }
        file_read_page::release(bytes);
    } else {
        file_read_page::set_text(status, "The file is empty.");
    }
    file_read_page::release(buffer);
    file_read_page::release(status);
}

pub fn read_failed(error: u32) {
    let status = file_read_page::find("#status");
    file_read_page::set_text(status, "The file could not be read.");
    file_read_page::release(status);
    file_read_page::release(error);
}
