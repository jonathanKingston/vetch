mod collections;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use collections::*;
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    let b = |index: usize| args[index] == "true";
    let list = |index: usize| -> Vec<u32> {
        args[index].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect()
    };
    let json = |text: String| format!("{text:?}");
    match operation {
        "byte_length" => byte_length(args[0]).to_string(),
        "greet" => json(greet(args[0], b(1))),
        "two_lines" => json(two_lines(args[0], args[1], b(2))),
        "copies" => json(copies(args[0])),
        "same" => same(args[0], args[1]).to_string(),
        "different" => different(args[0], args[1]).to_string(),
        "mentions" => mentions(args[0], args[1]).to_string(),
        "evens" => format!("{:?}", evens(u(0))),
        "total" => total(&list(0)).to_string(),
        "weighted_slice" => weighted_slice(&list(0)).to_string(),
        "indexed" => indexed(&list(0), u(1)).to_string(),
        "pop_twice" => pop_twice(u(0), u(1)).to_string(),
        "char_digest" => char_digest(args[0]).to_string(),
        "without_spaces" => json(without_spaces(args[0])),
        "low_bytes" => format!("{:?}", low_bytes(args[0])),
        "shout" => json(shout(args[0])),
        "opens_with" => opens_with(args[0], args[1]).to_string(),
        _ => unreachable!("unknown fixture operation"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        let (operation, args) = fields.split_first().unwrap();
        let outcome = panic::catch_unwind(|| evaluate(operation, args));
        println!("{}", outcome.unwrap_or_else(|_| "panic".to_owned()));
    }
}
