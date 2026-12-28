pub fn min_u32(left: u32, right: u32) -> u32 {
    left.min(right)
}

pub fn max_u32(left: u32, right: u32) -> u32 {
    left.max(right)
}

pub fn clamp_u32(value: u32, low: u32, high: u32) -> u32 {
    value.clamp(low, high)
}
