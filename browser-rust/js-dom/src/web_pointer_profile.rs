// The profile's generated ABI is private. This is an opt-in browser adapter,
// not part of the Lean-checked DOM boundary.
mod pointer_events_imports;

/// Pointer properties and element capture for the opt-in pointer profile.
/// Event handles expire when the synchronous Rust callback returns.
pub mod pointer_event {
    pub use super::pointer_events_imports::{
        pointer_client_x as client_x, pointer_client_y as client_y, pointer_id,
        pointer_on_cancel as on_cancel, pointer_on_down as on_down,
        pointer_on_lost_capture as on_lost_capture, pointer_on_move as on_move,
        pointer_on_up as on_up,
    };
}

/// Pointer capture on elements. Use an ID from the current PointerEvent.
pub mod pointer_capture {
    pub use super::pointer_events_imports::{
        pointer_has_capture as has_pointer_capture,
        pointer_release_capture as release_pointer_capture,
        pointer_set_capture as set_pointer_capture,
    };
}

/// The small set of page operations supplied by this profile.
pub mod pointer_page {
    pub use super::pointer_events_imports::{
        pointer_load as load, pointer_query_selector as query_selector,
        pointer_set_text as set_text_content, pointer_store as store,
        pointer_unlisten as remove_listener,
    };
}
