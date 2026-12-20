#![forbid(unsafe_code)]

use js_dom::audio_buffer_playback::{
    audio_buffer_source_node as source, audio_context as context, audio_node, runtime::*,
};

const BUTTON: u32 = 0;
const STATUS: u32 = 1;
const CONTEXT: u32 = 2;
const SOURCE: u32 = 3;
const LISTENER: u32 = 4;

pub fn mount() {
    store(BUTTON, find("#play"));
    store(STATUS, find("#result"));
    release(click(load(BUTTON)));
}

pub fn toggle() {
    disabled(load(BUTTON), true);
    let audio = context::new();
    if audio == 0 {
        text(load(STATUS), "AUDIO CONTEXT UNAVAILABLE");
        disabled(load(BUTTON), false);
        return;
    }
    store(CONTEXT, audio);
    context::resume(audio, 0);
}

pub fn resumed(_: u32) {
    let audio = load(CONTEXT);
    let buffer = context::create_buffer(audio, 1, 4410, 44100.0);
    let voice = context::create_buffer_source(audio);
    let destination = context::destination(audio);
    store(SOURCE, voice);
    if buffer == 0 || voice == 0 || destination == 0 {
        release(buffer);
        release(destination);
        finish("AUDIO SETUP FAILED");
        return;
    }
    source::set_buffer(voice, buffer);
    release(buffer);
    let connection = audio_node::connect(voice, destination);
    release(destination);
    if connection == 0 {
        finish("AUDIO CONNECTION FAILED");
        return;
    }
    release(connection);
    store(LISTENER, source::once_ended(voice, 0));
    source::start(voice, 0.0, 0.025, 0.05);
}

fn finish(status: &str) {
    remove_listener(load(LISTENER));
    let voice = load(SOURCE);
    audio_node::disconnect(voice);
    release(voice);
    let audio = load(CONTEXT);
    context::close(audio);
    release(audio);
    store(SOURCE, 0);
    store(CONTEXT, 0);
    store(LISTENER, 0);
    text(load(STATUS), status);
    disabled(load(BUTTON), false);
}

pub fn ended(_: u32) {
    finish("AUDIO BUFFER PASS");
}

pub fn failed(_: u32, error: u32) {
    release(error);
    finish("AUDIO RESUME FAILED");
}
