mod option_predicates;

use option_predicates::{absent, copied, present};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for selected in [false, true] {
        for n in [0, 1, 2, 17, 23, u32::MAX - 1, u32::MAX] {
            println!("present {selected} {n} {}", present(selected, n));
            println!("absent {selected} {n} {}", absent(selected, n));
            for use_copy in [false, true] {
                let result = panic::catch_unwind(|| copied(selected, n, use_copy));
                let expected = result.map_or_else(|_| "panic".into(), |value| value.to_string());
                println!("copied {selected} {n} {use_copy} {expected}");
            }
        }
    }
}
