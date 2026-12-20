// `for` loops over iterators in the default emitter: `usize` ranges, `.rev()`,
// `.step_by(n)`, arrays and slices by reference, `.iter()` and `.enumerate()`,
// plus `if let`, `_` and guarded arms on the `Option` that `next` returns.

fn triangle(n: usize) -> usize {
    let mut total = 0;
    for i in 0..n {
        total += i;
    }
    total
}

pub fn usize_sum(n: u32) -> u32 {
    triangle(n as usize) as u32
}

pub fn usize_mixed(a: u32, b: u32) -> u32 {
    let x = a as usize;
    let y = b as usize;
    let mut acc = x * 3 + y;
    acc -= x;
    acc /= 2;
    (acc % 1000) as u32
}

pub fn reversed(start: u32, end: u32) -> u32 {
    let mut digest = 0u32;
    for value in (start..end).rev() {
        digest = digest.wrapping_mul(31).wrapping_add(value);
    }
    digest
}

pub fn reversed_inclusive(start: i32, end: i32) -> i32 {
    let mut digest = 0i32;
    for value in (start..=end).rev() {
        digest = digest.wrapping_mul(17).wrapping_add(value);
    }
    digest
}

pub fn stepped(start: u32, end: u32, step: u32) -> u32 {
    let mut digest = 0u32;
    for value in (start..end).step_by(step as usize) {
        digest = digest.wrapping_mul(7).wrapping_add(value);
    }
    digest
}

fn sum_slice(items: &[u32]) -> u32 {
    let mut total = 0;
    for item in items {
        total += *item;
    }
    total
}

pub fn array_sum(a: u32, b: u32, c: u32) -> u32 {
    let items = [a, b, c, 7];
    let mut total = 0;
    for item in &items {
        total += *item;
    }
    total + sum_slice(&items)
}

pub fn weighted(a: u32, b: u32, c: u32) -> u32 {
    let items = [a, b, c];
    let mut total = 0;
    for (index, item) in items.iter().enumerate() {
        total += *item * (index as u32 + 1);
    }
    total
}

pub fn countdown_positions(n: u32) -> u32 {
    let mut digest = 0u32;
    for (position, value) in (0..n).rev().enumerate() {
        digest = digest.wrapping_mul(13).wrapping_add(value ^ position as u32);
    }
    digest
}

pub fn first_index_of(a: u32, b: u32, c: u32, wanted: u32) -> u32 {
    let items = [a, b, c];
    for (index, item) in items.iter().enumerate() {
        if *item == wanted {
            return index as u32;
        }
    }
    99
}

fn half(value: u32) -> Option<u32> {
    if value % 2 == 0 { Some(value / 2) } else { None }
}

fn parity(value: u32) -> Option<bool> {
    if value == 0 { None } else { Some(value % 2 == 0) }
}

pub fn classify(value: u32) -> u32 {
    match half(value) {
        Some(h) if h > 100 => 3,
        Some(0) => 2,
        Some(_) => 1,
        _ => 0,
    }
}

pub fn halves(value: u32) -> u32 {
    let mut total = 0;
    if let Some(h) = half(value) {
        total = h;
    }
    total
}

pub fn parity_code(value: u32) -> u32 {
    match parity(value) {
        Some(true) => 2,
        Some(false) => 1,
        None => 0,
    }
}
