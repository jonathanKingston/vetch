// Web media API for the generated browser profile. Raw ABI names are private.
mod tab_audio_imports;

/// Screen capture via the browser's MediaDevices API.
pub mod media_devices {
    pub use super::tab_audio_imports::{
        choose as get_display_media, supports_picker as supports_display_media,
    };
}

/// Track lists from a MediaStream.
pub mod media_stream {
    pub use super::tab_audio_imports::{
        all_tracks as get_tracks, audio_tracks as get_audio_tracks,
        video_tracks as get_video_tracks,
    };
}

/// MediaStreamTrack operations and events.
pub mod media_stream_track {
    pub use super::tab_audio_imports::{
        is_live, listen_ended as once_ended, settings as get_settings, stop_track as stop,
    };
}

/// Predicates on the browser's capture settings.
pub mod media_track_settings {
    pub use super::tab_audio_imports::is_tab as is_browser_surface;
}

/// AudioContext constructors, node factories, and playback lifecycle.
pub mod audio_context {
    pub use super::tab_audio_imports::{
        close_context as close, new_analyser as create_analyser, new_context as new,
        new_source as create_media_stream_source, resume, supports_audio as is_supported,
    };
}

/// Operations shared by Web Audio nodes.
pub mod audio_node {
    pub use super::tab_audio_imports::{connect, disconnected as disconnect};
}

/// Configuration for a Web Audio AnalyserNode.
pub mod analyser_node {
    pub use super::tab_audio_imports::{
        analyser_fft as set_fft_size, analyser_smoothing as set_smoothing_time_constant,
    };
}

/// Page wiring for the visualizer profile. This is not a Web API.
pub mod tab_audio_runtime {
    pub use super::tab_audio_imports::{
        click, create_stage, disabled, error_named, find, hidden, item, length, load, pagehide,
        release, remove_listener, request_frame, stage_update, store, text,
    };
}
