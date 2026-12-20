include!("host_imports.rs");

pub fn mount() {
    load_asset("payload.bin", 1);
    load_asset("missing.bin", 2);
    load_asset("../other.bin", 3);
    load_asset("redirect.bin", 4);
}

pub fn loaded(token: u32, buffer: u32) {
    let count = byte_length(buffer);
    let bytes = byte_view(buffer);
    let matched = bytes != 0
        && byte_at(bytes, 0) == 1
        && byte_at(bytes, 1) == 2
        && byte_at(bytes, 2) == 3
        && byte_at(bytes, 3) == 4;
    release(bytes);
    release(buffer);
    if token == 1 && count == 4 && matched {
        report(" valid receipt.");
    } else {
        report(" unexpected asset.");
    }
}

pub fn failed(token: u32, error: u32) {
    release(error);
    if token == 2 {
        report(" missing refused.");
    } else if token == 3 {
        report(" traversal refused.");
    } else if token == 4 {
        report(" redirect refused.");
    } else {
        report(" unexpected failure.");
    }
}
