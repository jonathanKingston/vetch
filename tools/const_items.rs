// Scalar `const` items in the default emitter.

const LIMIT: u32 = 10;
const DOUBLE: u32 = LIMIT * 2;
const ENABLED: bool = true;
const SCALE: f64 = 1.5;
const OFFSET: i32 = -7;
const MASK: u32 = (1 << 4) - 1;

struct Tier;

impl Tier {
    const TOP: u32 = 3;
}

pub fn capped(value: u32) -> u32 {
    if value > LIMIT { LIMIT } else { value }
}

pub fn doubled(value: u32) -> u32 {
    value + DOUBLE
}

pub fn enabled(value: bool) -> bool {
    value && ENABLED
}

pub fn scaled(value: f64) -> f64 {
    value * SCALE
}

pub fn shifted(value: i32) -> i32 {
    value + OFFSET
}

pub fn masked(value: u32) -> u32 {
    value & MASK
}

pub fn tier(value: u32) -> u32 {
    if value > Tier::TOP { Tier::TOP } else { value }
}
