mod ranges;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use ranges::*;
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    match operation {
        "sum" => sum(unsigned(0), unsigned(1)).to_string(),
        "count_inclusive" => count_inclusive(unsigned(0), unsigned(1)).to_string(),
        "signed_sum" => signed_sum(int(0), int(1)).to_string(),
        "first_multiple" => first_multiple(unsigned(0), unsigned(1), unsigned(2)).to_string(),
        "grid" => grid(unsigned(0), unsigned(1)).to_string(),
        "countdown" => countdown(int(0), int(1)).to_string(),
        _ => unreachable!("unknown fixture operation"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        let (operation, args) = fields.split_first().unwrap();
        let outcome = panic::catch_unwind(|| evaluate(operation, args));
        println!("{}", outcome.unwrap_or_else(|_| "panic".to_owned()));
    }
}
