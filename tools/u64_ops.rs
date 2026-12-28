// `u64` exports, comparisons and checked arithmetic in shared Core.
// A `u64` crosses the boundary as a BigInt, as with wasm-bindgen.

pub fn id_u64(value: u64) -> u64 {
    value
}

pub fn less_u64(left: u64, right: u64) -> bool {
    left < right
}

pub fn at_most_u64(left: u64, right: u64) -> bool {
    left <= right
}

pub fn same_u64(left: u64, right: u64) -> bool {
    left == right
}

pub fn larger_u64(left: u64, right: u64) -> u64 {
    if left > right { left } else { right }
}

pub fn add_u64(left: u64, right: u64) -> u64 {
    left + right
}

pub fn sub_u64(left: u64, right: u64) -> u64 {
    left - right
}

pub fn spread_u64(low: u64, high: u64, step: u64) -> u64 {
    let span = high - low;
    span + step
}

pub fn add_literal_u64(value: u64) -> u64 {
    value + 300
}

pub fn shl_u64(left: u64, right: u64) -> u64 {
    left << right
}

pub fn shr_u64(left: u64, right: u64) -> u64 {
    left >> right
}

// Rust defaults the count to i32 even though the operand and result are u64.
pub fn shl_literal_u64(value: u64) -> u64 {
    value << 63
}

pub fn shr_literal_u64(value: u64) -> u64 {
    value >> 32
}

pub fn mul_u64(left: u64, right: u64) -> u64 {
    left * right
}

pub fn wrapping_mul_u64(left: u64, right: u64) -> u64 {
    left.wrapping_mul(right)
}

pub fn xor_u64(left: u64, right: u64) -> u64 {
    left ^ right
}

pub fn byte_to_u64(x: u8) -> u64 {
    x as u64
}

pub fn word_to_u64(x: u32) -> u64 {
    x as u64
}

pub fn u64_to_byte(x: u64) -> u8 {
    x as u8
}

pub fn u64_to_word(x: u64) -> u32 {
    x as u32
}

pub fn byte_from(x: u8) -> u64 {
    u64::from(x)
}

pub fn word_from(x: u32) -> u64 {
    u64::from(x)
}

pub fn upper_product(a: u32, b: u32) -> u32 {
    (((a as u64) * (b as u64)) >> 32) as u32
}
