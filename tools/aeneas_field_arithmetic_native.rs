mod aeneas_field_arithmetic;

use aeneas_field_arithmetic::{Pixel, across, difference, offset, plus, sum};
use std::panic;

fn row(f: impl FnOnce() -> u32 + panic::UnwindSafe) {
    match panic::catch_unwind(f) {
        Ok(result) => println!("{result}"),
        Err(_) => println!("panic"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for x in [0, 1, 17, u32::MAX - 1, u32::MAX] {
        row(|| plus(x));
        for y in [0, 1, 17, u32::MAX - 1, u32::MAX] {
            row(|| difference(Pixel { x, y }));
            row(|| across(Pixel { x, y }, Pixel { x: y, y: x }));
            row(|| offset(&Pixel { x, y }, x));
            row(|| sum(Pixel { x, y }));
        }
    }
}
