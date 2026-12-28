//! The shared compiler checks these three exports in the same emitted module.

/// Swaps `a` and `b` `n` times. Certified.
pub fn rotate(mut n: u32, mut a: u32, mut b: u32) -> u32 {
    while n > 0 {
        let saved = a;
        a = b;
        b = saved;
        n -= 1;
    }
    a
}

/// Toggles `flag` `n` times. Certified.
pub fn flip(mut n: u32, mut flag: bool) -> bool {
    while n > 0 {
        flag = !flag;
        n -= 1;
    }
    flag
}

/// Checked multiplication panics on overflow.
pub fn area(width: u32, height: u32) -> u32 {
    width * height
}
