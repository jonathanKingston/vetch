mod ord_methods;

use ord_methods::{clamp_u32, max_u32, min_u32};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let words = [
        0,
        1,
        2,
        17,
        0x7fff_ffff,
        0x8000_0000,
        u32::MAX - 1,
        u32::MAX,
    ];
    for low in words {
        for high in words {
            println!("min_u32 {low} {high} {}", min_u32(low, high));
            println!("max_u32 {low} {high} {}", max_u32(low, high));
            for value in words {
                let result = panic::catch_unwind(|| clamp_u32(value, low, high));
                let expected = result.map_or_else(|_| "panic".into(), |v| v.to_string());
                println!("clamp_u32 {value} {low} {high} {expected}");
            }
        }
    }
}
