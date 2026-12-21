// By-value and borrowed reads from a flat pair share the same live
// observation contract. Exercise both positions and avoid a common selector.
pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub fn first(v: Pixel) -> u32 {
    v.x
}

pub fn second(v: &Pixel) -> u32 {
    v.y
}
