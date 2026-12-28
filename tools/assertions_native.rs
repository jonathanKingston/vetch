mod assertions;

use std::io::{self, BufRead};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let name = fields.next().unwrap();
        let value = fields.next().unwrap().parse().unwrap();
        // Invalid test data must never look like a panic in the Rust source.
        let result = match name {
            "assert_below" => {
                let limit = fields.next().unwrap().parse().unwrap();
                panic::catch_unwind(|| assertions::assert_below(value, limit))
            }
            "debug_enabled" => {
                let enabled = fields.next().unwrap().parse().unwrap();
                panic::catch_unwind(|| assertions::debug_enabled(value, enabled))
            }
            "unreachable_code" => panic::catch_unwind(|| assertions::unreachable_code(value)),
            _ => panic!("unknown assertion fixture"),
        };
        match result {
            Ok(output) => println!("{output}"),
            Err(_) => println!("panic"),
        }
    }
}
