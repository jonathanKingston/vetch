pub fn copy_bytes(bytes: &[u8]) -> Vec<u8> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        result.push(bytes[i]);
        i += 1;
    }
    result
}

pub fn utf8_bytes(text: &str) -> Vec<u8> {
    copy_bytes(text.as_bytes())
}

// `String::as_bytes` has the same byte indexing rules as `str::as_bytes`.
pub fn utf8_byte(text: &str, index: u32) -> u8 {
    text.to_owned().as_bytes()[index as usize]
}

pub fn last(bytes: &mut Vec<u8>) -> u32 {
    match bytes.pop() {
        Some(x) => x as u32,
        None => 256,
    }
}

// This fixture tests the JS Array ABI. A byte slice would take a Uint8Array.
#[expect(clippy::ptr_arg)]
pub fn at(bytes: &Vec<u8>, i: u32) -> u32 {
    bytes[i as usize] as u32
}
