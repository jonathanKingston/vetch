mod aeneas_field_paths;

use aeneas_field_paths::{Group, Pixel, choose, from_right, nested, plus};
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
            row(|| choose(Pixel { x, y }, true));
            row(|| choose(Pixel { x, y }, false));
            let group = || Group {
                a: Pixel { x, y },
                b: Pixel {
                    x: y,
                    y: x.wrapping_add(1),
                },
            };
            row(|| nested(group()));
            row(|| from_right(group()));
        }
    }
}
