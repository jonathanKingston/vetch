// `str::split(&str)`, `str::bytes()` and `String::len` in the owned
// collection subset of the default emitter.

pub fn piece_count(text: &str, separator: &str) -> u32 {
    let mut count = 0;
    for _ in text.split(separator) {
        count += 1;
    }
    count
}

pub fn longest_piece(text: &str, separator: &str) -> String {
    let mut best = String::new();
    for piece in text.split(separator) {
        if piece.len() > best.len() {
            best = piece.to_string();
        }
    }
    best
}

pub fn words(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for word in text.split(" ") {
        if !word.is_empty() {
            out.push(word.to_string());
        }
    }
    out
}

pub fn byte_sum(text: &str) -> u32 {
    let mut total = 0;
    for byte in text.bytes() {
        total += byte as u32;
    }
    total
}

pub fn high_bytes(text: &str) -> u32 {
    let mut count = 0;
    for (index, byte) in text.bytes().enumerate() {
        if byte >= 0x80 {
            count += index as u32 + 1;
        }
    }
    count
}

pub fn owned_len(text: &str) -> u32 {
    let mut owned = text.to_string();
    owned.push_str("!");
    owned.len() as u32
}
