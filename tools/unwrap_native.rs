mod unwrap;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use unwrap::*;
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    match operation {
        "half_unwrap" => half_unwrap(unsigned(0)).to_string(),
        "half_expect" => half_expect(unsigned(0)).to_string(),
        "half_or" => half_or(unsigned(0), unsigned(1)).to_string(),
        "checked" => checked(int(0), int(1)).to_string(),
        "parse_unwrap" => parse_unwrap(unsigned(0)).to_string(),
        "parse_expect" => parse_expect(unsigned(0)).to_string(),
        "parse_or" => parse_or(unsigned(0)).to_string(),
        "check_unwrap" => check_unwrap(int(0)).to_string(),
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
