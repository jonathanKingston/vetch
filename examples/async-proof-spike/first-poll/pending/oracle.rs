use std::task::Poll::{Pending, Ready};
use subject::{Trace::*, drive};
fn main() {
    for lo in 0..=u16::MAX as u32 {
        for x in [lo, u32::MAX - lo, lo * 0x10001] {
            assert!(matches!(drive(x, false, false), Before));
            assert!(matches!(drive(x, false, true), Before));
            assert!(matches!(drive(x, true, false), Once(Pending)));
            assert!(matches!(drive(x, true, true), Twice(Pending, Ready(y)) if y == x.wrapping_add(1)));
        }
    }
}
