// The same bounded, 4 × 4 Bayer threshold kernel in all four browser paths.
// Each input sample is an 8-bit luminance. Return up to 16 ink bits (1 = ink)
// for the row, least-significant bit first. Browser decoding and display are separate.
pub fn ink_bits(row: &[u8], y: u32, start: u32, len: u32) -> u32 {
    if y > 383 || start > 384 || len > 16 || start + len > 384 {
        panic!("invalid print geometry");
    }
    let mut bits = 0u32;
    let mut place = 1u32;
    let mut offset = 0u32;
    loop {
        if offset == len { break; }
        let x = start + offset;
        // B2 = [[0,2],[3,1]]. B4 = 4 * B2(low bits) + B2(high bits).
        let xl = x % 2;
        let yl = y % 2;
        let xh = (x % 4) > 1;
        let yh = (y % 4) > 1;
        let mut fine = 0u32;
        if yl == 0 {
            if xl == 1 { fine = 2; }
        } else if xl == 0 { fine = 3; } else { fine = 1; }
        let mut coarse = 0u32;
        if !yh {
            if xh { coarse = 2; }
        } else if !xh { coarse = 3; } else { coarse = 1; }
        let twice = fine + fine;
        let rank = twice + twice + coarse;
        let t2 = rank + rank;
        let t4 = t2 + t2;
        let t8 = t4 + t4;
        if (row[x as usize] as u32) < t8 + t8 + 8 { bits += place; }
        place += place;
        offset += 1;
    }
    bits
}
