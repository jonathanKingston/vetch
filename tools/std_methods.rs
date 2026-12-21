// Derives and everyday std methods in the default emitter: `Clone`/`Copy`,
// `PartialEq` and `Default` derives on records, ignored `Debug` derives,
// `Ord::min`/`max`/`clamp`, and integer methods such as `pow`, `abs`,
// `saturating_*`, `count_ones` and `rotate_*`.

#[derive(Debug, Clone, Copy, PartialEq, Default)]
struct Point {
    x: u32,
    y: i32,
    on: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape {
    Dot,
    Line(u32),
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Tagged {
    shape: Shape,
    weight: u32,
}

fn shift(mut p: Point, dx: u32) -> Point {
    p.x += dx;
    p
}

pub fn copy_is_independent(a: u32, b: i32) -> u32 {
    let p = Point { x: a, y: b, on: true };
    let q = p;
    let r = shift(q, 1);
    // `p` and `q` are copies, so moving `q` into `shift` leaves both intact.
    p.x + q.x + r.x
}

pub fn clone_then_mutate(a: u32) -> u32 {
    let p = Point { x: a, y: 0, on: false };
    let mut q = p.clone();
    q.x = 7;
    p.x * 10 + q.x
}

pub fn points_equal(a: u32, b: i32, c: u32, d: i32) -> bool {
    Point { x: a, y: b, on: true } == Point { x: c, y: d, on: true }
}

pub fn points_differ(a: u32, b: u32) -> bool {
    Point { x: a, y: 0, on: true } != Point { x: b, y: 0, on: false }
}

pub fn tagged_equal(a: u32, b: u32, dot: bool) -> bool {
    let shape = if dot { Shape::Dot } else { Shape::Line(a) };
    let left = Tagged { shape, weight: b };
    let right = left;
    left == right && left.shape == Shape::Line(a)
}

pub fn default_point(add: u32) -> u32 {
    let p = Point::default();
    if p.on || p.y != 0 { 0 } else { p.x + add }
}

pub fn min_u32(a: u32, b: u32) -> u32 {
    a.min(b)
}

pub fn max_i32(a: i32, b: i32) -> i32 {
    a.max(b)
}

pub fn clamp_u32(v: u32, low: u32, high: u32) -> u32 {
    v.clamp(low, high)
}

pub fn pow_u32(base: u32, exp: u32) -> u32 {
    base.pow(exp)
}

pub fn pow_i32(base: i32, exp: u32) -> i32 {
    base.pow(exp)
}

pub fn abs_i32(v: i32) -> i32 {
    v.abs()
}

pub fn unsigned_abs_i32(v: i32) -> u32 {
    v.unsigned_abs()
}

pub fn abs_diff_u32(a: u32, b: u32) -> u32 {
    a.abs_diff(b)
}

pub fn abs_diff_i32(a: i32, b: i32) -> u32 {
    a.abs_diff(b)
}

pub fn signum_i32(v: i32) -> i32 {
    v.signum()
}

pub fn saturating_u32(a: u32, b: u32) -> u32 {
    a.saturating_add(b) / 2 + a.saturating_sub(b) / 2
}

pub fn saturating_i32(a: i32, b: i32) -> i32 {
    a.saturating_add(b) / 2 + a.saturating_sub(b) / 2
}

pub fn bit_counts(v: u32) -> u32 {
    v.count_ones() * 10000 + v.leading_zeros() * 100 + v.trailing_zeros()
}

pub fn signed_bit_counts(v: i32) -> u32 {
    v.count_ones() * 10000 + v.leading_zeros() * 100 + v.trailing_zeros()
}

pub fn power_of_two(v: u32) -> bool {
    v.is_power_of_two()
}

pub fn rotate(v: u32, n: u32) -> u32 {
    v.rotate_left(n) ^ v.rotate_right(n / 2)
}
