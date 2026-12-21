mod file_read_imports;

/// Access the local files selected by the user through a file input.
pub mod file_list {
    pub use super::file_read_imports::{input_files as from_input, item};
}

/// Read a local Blob (or File) as bytes. Completion and failure are delivered
/// to the profile's Rust callbacks. No file data is uploaded.
pub mod blob {
    pub use super::file_read_imports::read_array_buffer as array_buffer;
}

/// Inspect a buffer returned by the browser. All handles belong to this page.
pub mod array_buffer {
    pub use super::file_read_imports::{byte_at, byte_length, uint8_view};
}

/// Wiring for the local file fixture, rather than an additional browser API.
pub mod file_read_page {
    pub use super::file_read_imports::{find, listen_for_selection, release, set_text};
}
