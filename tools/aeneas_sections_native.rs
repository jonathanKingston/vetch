mod aeneas_sections;
use aeneas_sections::{Sample, difference, flip, one, put};
use std::panic;

fn row(tag: u32) -> Sample {
    Sample { tag, active: false }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for a in [0, 1, 31, u32::MAX] {
        for b in [0, 1, 31, u32::MAX] {
            let mut x = row(a);
            flip(&mut x);
            println!("{},{}", x.tag, x.active);
            for op in [one, difference] {
                match panic::catch_unwind(|| op(row(a), row(b))) {
                    Ok(v) => println!("{v}"),
                    Err(_) => println!("panic"),
                }
            }
            put(&mut x, b);
            println!("{},{}", x.tag, x.active);
        }
    }
}
