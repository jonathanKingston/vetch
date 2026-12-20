pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn exchange(value: &mut Pixel) {
    let first = value.x;
    value.x = value.y;
    value.y = first;
}

pub fn plus(value: u32) -> u32 {
    value + 1
}

pub fn put(value: &mut Pixel, input: u32) {
    value.x = input;
}

pub fn flip(value: &mut Sample) {
    value.active = !value.active;
}

pub fn copy_tag(dst: &mut Sample, src: &Sample) {
    dst.tag = src.tag;
}

// This yields the same functional term as exchange, without a writable loan.
pub fn fresh(value: Pixel) -> Pixel {
    Pixel {
        x: value.y,
        y: value.x,
    }
}

// Rust passes this value through unchanged. The JavaScript caller observes
// the same object, even if all its field values happen to be equal.
pub fn identity(value: Pixel) -> Pixel {
    value
}

pub fn reload(mut value: Pixel, input: u32) -> u32 {
    value.x = input;
    value.x
}

// Its extracted result agrees with reload, but there is no setter.
pub fn ignore(_value: Pixel, input: u32) -> u32 {
    input
}

pub fn reverse(value: &mut Pixel) {
    let second = value.y;
    value.y = value.x;
    value.x = second;
}
