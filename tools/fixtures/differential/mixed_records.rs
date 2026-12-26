// Scalar exports with private payloads, static dispatch and value copies.
#[derive(Clone, Copy)]
struct Meter {
    count: u32,
}

enum Action {
    Skip,
    Add(u32),
}

fn choose<T: Copy>(left: T, right: T, first: bool) -> T {
    if first { left } else { right }
}

pub fn increment(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub fn update(x: u32, y: u32, first: bool) -> u32 {
    let original = Meter { count: x };
    let mut working = choose(original, Meter { count: y }, first);
    let action = if first { Action::Add(y) } else { Action::Skip };
    if let Action::Add(n) = action {
        working.count = working.count.wrapping_add(n);
    }
    original.count ^ working.count
}

pub fn sum_even(start: u32, end: u32) -> u32 {
    let mut total = 0u32;
    for offset in (0..=end % 8).rev() {
        total = start.checked_add(offset).map(|x| total.wrapping_add(x & !1)).unwrap_or(total);
    }
    total
}

pub fn narrow(x: u64) -> u32 {
    x as u32
}

pub fn high(x: u64) -> u32 {
    ((x as usize) >> 32) as u32
}

pub fn shifted(x: u64, by: u32) -> u64 {
    x << by
}

pub fn to_byte(x: f64) -> u8 {
    x as u8
}

pub fn to_word(x: f64) -> u64 {
    x as u64
}

pub fn signed_zero(x: f64) -> f64 {
    -x
}
