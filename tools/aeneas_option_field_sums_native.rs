#[path = "sample.rs"]
mod sample;

use sample::{Sample, build, one};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let words = [0, 1, 37, 0x80000000, u32::MAX - 1, u32::MAX];
    for x in words {
        assert!(build(x, false).is_none());
        println!("none");
        let row = build(x, true).unwrap();
        println!("{} {}", row.tag, row.active);
        for y in words {
            match panic::catch_unwind(|| {
                one(
                    build(x, true).unwrap(),
                    Sample {
                        tag: y,
                        active: false,
                    },
                )
            }) {
                Ok(n) => println!("{n}"),
                Err(_) => println!("panic"),
            }
        }
    }
}
