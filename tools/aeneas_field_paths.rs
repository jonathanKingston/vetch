pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub fn choose(p: Pixel, left: bool) -> u32 {
    if left { p.x } else { p.y }
}

pub fn plus(input: u32) -> u32 {
    input + 1
}

pub struct Group {
    pub a: Pixel,
    pub b: Pixel,
}

pub fn nested(p: Group) -> u32 {
    p.a.x + p.b.x
}

pub fn from_right(p: Group) -> u32 {
    p.b.y - p.a.x
}
