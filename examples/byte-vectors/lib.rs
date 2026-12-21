pub fn copy_bytes(bytes: &[u8]) -> Vec<u8> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        result.push(bytes[i]);
        i += 1;
    }
    result
}

pub fn last(bytes: &mut Vec<u8>) -> u32 {
    match bytes.pop() {
        Some(x) => x as u32,
        None => 256,
    }
}

pub fn at(bytes: &Vec<u8>, i: u32) -> u32 {
    bytes[i as usize] as u32
}
