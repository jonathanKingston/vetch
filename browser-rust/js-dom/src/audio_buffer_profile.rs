// The AudioBuffer profile uses a separate host module and callback table.
mod audio_buffer_imports;

/// Buffered Web Audio playback, using handles scoped to the emitted browser module.
pub mod audio_buffer_playback {
    pub mod audio_context {
        pub use super::super::audio_buffer_imports::{
            close_context as close, create_buffer, create_buffer_source, destination,
            new_context as new, resume,
        };
    }

    pub mod audio_buffer_source_node {
        pub use super::super::audio_buffer_imports::{
            listen_ended as once_ended, set_buffer, start_buffer as start, stop_buffer as stop,
        };
    }

    pub mod audio_node {
        pub use super::super::audio_buffer_imports::{connect, disconnected as disconnect};
    }

    pub mod runtime {
        pub use super::super::audio_buffer_imports::{
            click, disabled, find, load, release, remove_listener, store, text,
        };
    }
}
