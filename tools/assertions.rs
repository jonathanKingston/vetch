// Explicit Charon assertions and both polarities of their expected condition.

pub fn assert_below(value: u32, limit: u32) -> u32 {
    assert!(value < limit);
    value + 1
}

pub fn debug_enabled(value: u32, enabled: bool) -> u32 {
    debug_assert!(enabled && value > 0, "expected a positive value");
    value
}

pub fn unreachable_code(value: u32) -> u32 {
    if value > 99 {
        unreachable!();
    }
    value
}
