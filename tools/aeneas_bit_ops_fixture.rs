//! Bitwise operators on u32 for the Aeneas-route checker
//! (tools/certify_aeneas_units.py).

pub fn mask(x: u32, y: u32) -> u32 {
    x & y
}

pub fn merge(x: u32, y: u32) -> u32 {
    x | y
}

pub fn toggle(x: u32, y: u32) -> u32 {
    x ^ y
}

/// Constants above 2^31 reach JavaScript's sign bit.
pub fn high_bits(x: u32) -> u32 {
    (x & 0xffff_0000) ^ 0x8000_0001
}

/// A bitwise result is an ordinary u32: compare it and add to it.
pub fn shared(x: u32, y: u32) -> bool {
    x & y != 0
}

pub fn bumped(x: u32, y: u32) -> u32 {
    let low = x & 0xff;
    (low | y) + 1
}
