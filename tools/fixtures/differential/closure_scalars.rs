//! Regression for the hand-written differential driver. This comment
//! mentions pub fn phantom(n: u32) -> u32 without defining an export.
#![forbid(unsafe_code)]

type Word = u64;

// Keep the unspaced arrow. The old driver skipped this export, and its
// native helper named `show` collided with the function in this crate.
#[rustfmt::skip]
pub fn show(n: i32)->i32 {
    let step = |value: i32| value + 3;
    step(n)
}

pub fn capture(value: Word, offset: Word) -> Word {
    let add = |n: Word| n + offset;
    add(value)
}
