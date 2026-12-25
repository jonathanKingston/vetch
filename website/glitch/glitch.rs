// One row schedule for all renderers. The browser decodes and composites pixels.
#[unsafe(no_mangle)]
pub extern "C" fn row_recipe(
    y: u32,
    seed: u32,
    block: u32,
    tear: u32,
    split: u32,
    style: u32,
) -> u32 {
    let row = y % 1024;
    let mut band = row - row % 4;
    if block > 7 {
        band = row - row % 8;
    }
    if block > 15 {
        band = row - row % 16;
    }
    if block > 31 {
        band = row - row % 32;
    }
    let k = seed % 4096 + band + (style % 4 + style % 4 + style % 4);
    let p2 = k + k;
    let p4 = p2 + p2;
    let p8 = p4 + p4;
    let p16 = p8 + p8;
    let p32 = p16 + p16;
    let p64 = p32 + p32;
    let salt = p64 + p8 + k;
    let mix = (salt % 512 + salt % 64 + p4 % 512) % 512;
    let strength = if tear > 100 { 100 } else { tear };
    let mut shift = 120;
    if mix % 128 < strength {
        let movement = (mix % 64 + strength) % 64;
        if mix % 2 == 0 {
            shift -= movement;
        } else {
            shift += movement;
        }
    }
    let colour = if split > 40 { 40 } else { split };
    let grain = (salt + row + row + row + mix + mix) % 256;
    let colour1 = colour + colour;
    let colour2 = colour1 + colour1;
    let colour3 = colour2 + colour2;
    let colour4 = colour3 + colour3;
    let colour5 = colour4 + colour4;
    let colour6 = colour5 + colour5;
    let colour7 = colour6 + colour6;
    let colour8 = colour7 + colour7;
    let grain1 = grain + grain;
    let grain2 = grain1 + grain1;
    let grain3 = grain2 + grain2;
    let grain4 = grain3 + grain3;
    let grain5 = grain4 + grain4;
    let grain6 = grain5 + grain5;
    let grain7 = grain6 + grain6;
    let grain8 = grain7 + grain7;
    let grain9 = grain8 + grain8;
    let grain10 = grain9 + grain9;
    let grain11 = grain10 + grain10;
    let grain12 = grain11 + grain11;
    let grain13 = grain12 + grain12;
    let grain14 = grain13 + grain13;
    let grain15 = grain14 + grain14;
    let grain16 = grain15 + grain15;
    shift + colour8 + grain16
}

pub fn stream(
    _unused: &[u8],
    y: u32,
    seed: u32,
    block: u32,
    tear: u32,
    split: u32,
    style: u32,
) -> u32 {
    row_recipe(y, seed, block, tear, split, style)
}
