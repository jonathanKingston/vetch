mod aeneas_text_moves;

use aeneas_text_moves::{keep, minus, plus};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for input in [
        "",
        "a",
        "a\0z",
        "\n\t",
        "é",
        "e\u{301}",
        "🙂",
        "中",
        "\u{feff}x",
    ] {
        let out = keep(input.to_owned());
        println!("[{:?},{:?}]", input.as_bytes(), out.as_bytes());
    }
    for n in [0, 1, 2, u32::MAX - 1, u32::MAX] {
        for f in [plus, minus] {
            if let Ok(k) = panic::catch_unwind(|| f(n)) {
                println!("{k}");
            } else {
                println!("panic");
            }
        }
    }
}
