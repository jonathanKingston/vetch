mod canvas_download_imports;

pub mod canvas_download {
    /// Encode a local canvas and request a PNG download. The filename must
    /// have a 1–120 character ASCII stem beginning with a letter or digit,
    /// followed by letters, digits, underscores or hyphens, then ".png".
    /// The Rust export dispatched(token, ok) reports click dispatch only.
    /// The pagehide event cancels pending exports without further callbacks.
    pub use super::canvas_download_imports::download_png;
}

/// Page wiring for the standalone download profile.
pub mod canvas_download_runtime {
    use super::canvas_download_imports as host;
    pub use host::download_status as set_status;

    /// Install once for this button's lifetime. The DOM owns the listener.
    pub fn on_save(button_id: &str, token: u32) -> bool {
        let listener = host::download_click(button_id, token);
        host::download_release(listener);
        listener != 0
    }
}
