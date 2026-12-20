pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub fn difference(p: Pixel) -> u32 {
    p.x - p.y
}

pub fn plus(input: u32) -> u32 {
    input + 1
}

pub fn across(a: Pixel, b: Pixel) -> u32 {
    a.x - b.x
}

pub fn offset(p: &Pixel, k: u32) -> u32 {
    p.y + k
}

pub fn sum(p: Pixel) -> u32 {
    p.x + p.y
}
