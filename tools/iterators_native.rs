mod iterators;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use iterators::*;
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    let i = |index: usize| args[index].parse::<i32>().unwrap();
    match operation {
        "usize_sum" => usize_sum(u(0)).to_string(),
        "usize_mixed" => usize_mixed(u(0), u(1)).to_string(),
        "reversed" => reversed(u(0), u(1)).to_string(),
        "reversed_inclusive" => reversed_inclusive(i(0), i(1)).to_string(),
        "stepped" => stepped(u(0), u(1), u(2)).to_string(),
        "array_sum" => array_sum(u(0), u(1), u(2)).to_string(),
        "weighted" => weighted(u(0), u(1), u(2)).to_string(),
        "countdown_positions" => countdown_positions(u(0)).to_string(),
        "first_index_of" => first_index_of(u(0), u(1), u(2), u(3)).to_string(),
        "classify" => classify(u(0)).to_string(),
        "halves" => halves(u(0)).to_string(),
        "parity_code" => parity_code(u(0)).to_string(),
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
