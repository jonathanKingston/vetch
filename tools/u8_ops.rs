// `u8` exports, comparisons, casts and checked arithmetic in the default emitter.

pub fn id_u8(value: u8) -> u8 {
    value
}

pub fn widen_u8(value: u8) -> u32 {
    value as u32
}

pub fn narrow_u32(value: u32) -> u8 {
    value as u8
}

pub fn less_u8(left: u8, right: u8) -> bool {
    left < right
}

pub fn at_most_u8(left: u8, right: u8) -> bool {
    left <= right
}

pub fn same_u8(left: u8, right: u8) -> bool {
    left == right
}

pub fn larger_u8(left: u8, right: u8) -> u8 {
    if left > right { left } else { right }
}

pub fn add_u8(left: u8, right: u8) -> u8 {
    left + right
}

pub fn sub_u8(left: u8, right: u8) -> u8 {
    left - right
}

pub fn spread_u8(low: u8, high: u8, step: u8) -> u8 {
    let span = high - low;
    span + step
}

pub fn mul_u8(left: u8, right: u8) -> u8 {
    left * right
}

pub fn div_u8(left: u8, right: u8) -> u8 {
    left / right
}

pub fn rem_u8(left: u8, right: u8) -> u8 {
    left % right
}
