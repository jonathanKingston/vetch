// One 16-point batch. Each consecutive x/y byte pair is a distinct point;
// bit i corresponds to local point i, even when coordinates are duplicated.
pub fn select_bits(points: &[u8], n: u32, left: u32, top: u32, right: u32, bottom: u32) -> u32 {
    if n > 16 || right > 255 || bottom > 255 || left > right || top > bottom {
        panic!("invalid brush selection");
    }
    let mut offset = 0u32;
    let mut i = 0u32;
    let mut bits = 0u32;
    let mut place = 1u32;
    loop {
        if i == n { break; }
        let x = points[offset as usize] as u32;
        let y = points[(offset + 1) as usize] as u32;
        if !(x < left) && !(x > right) && !(y < top) && !(y > bottom) { bits += place; }
        place += place;
        offset += 2;
        i += 1;
    }
    bits
}
