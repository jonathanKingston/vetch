//! One decimal digit per call using only checked addition and subtraction.
//! Each chunk is ten times a power of 256. At most 25 + 3 * 255 iterations.
#![forbid(unsafe_code)]

pub struct Digit {
    pub rest: u32,
    pub ascii: u32,
}

pub fn decimal_step(mut n: u32) -> Digit {
    let mut q = 0;
    while n > 9 {
        if n >= 167_772_160 {
            n -= 167_772_160;
            q += 16_777_216;
        } else if n >= 655_360 {
            n -= 655_360;
            q += 65_536;
        } else if n >= 2_560 {
            n -= 2_560;
            q += 256;
        } else {
            n -= 10;
            q += 1;
        }
    }
    Digit {
        rest: q,
        ascii: 48 + n,
    }
}
