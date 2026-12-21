// `u64` exports, comparisons and checked arithmetic in the default emitter.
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
