include!("host_imports.rs");

pub fn mount() {
    let cancelled = request_frame(1);
    cancel_frame(cancelled);
    request_frame(2);
}

pub fn frame(token: u32, timestamp: f64) {
    if token == 2 && timestamp > 0.0 {
        report("frame delivered");
    } else {
        report("unexpected frame");
    }
}
