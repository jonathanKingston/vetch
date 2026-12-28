//! Small companion cases for the registry lookup, including short extents.
#![no_std]

const fn classify(n: u8) -> u8 {
    if n < 5 { n + 10 } else { n - 5 }
}

const GENERATED: &[u8; 8] = &{
    let mut items = [29; 8];
    let mut i = 0;
    while i < 8 {
        items[i] = classify(i as u8);
        i += 1;
    }
    items
};
const VALUES: [u8; 5] = [1, 9, 33, 255, 2];
const BYTES: &[u8; 5] = b"abcde";

pub fn generated(x: u8) -> u8 {
    GENERATED[x as usize]
}

pub fn values(x: u8) -> u8 {
    VALUES[x as usize]
}

pub fn bytes(x: u8) -> u8 {
    BYTES[x as usize]
}

// This immutable static has identity and a distinct borrow schedule.
static BUFFER: &[u8; 5] = b"abcde";
pub fn static_read(x: u8) -> u8 {
    BUFFER[x as usize]
}

// This expression introduces an additional promoted global.
const PROMOTED: &[u8; 3] = &[1, 2, 3];
pub fn promoted(x: u8) -> u8 {
    PROMOTED[x as usize]
}
