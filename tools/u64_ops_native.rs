mod u64_ops;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use u64_ops::*;
    let long = |index: usize| args[index].parse::<u64>().unwrap();
    match operation {
        "id_u64" => id_u64(long(0)).to_string(),
        "less_u64" => less_u64(long(0), long(1)).to_string(),
        "at_most_u64" => at_most_u64(long(0), long(1)).to_string(),
        "same_u64" => same_u64(long(0), long(1)).to_string(),
        "larger_u64" => larger_u64(long(0), long(1)).to_string(),
        "add_u64" => add_u64(long(0), long(1)).to_string(),
        "sub_u64" => sub_u64(long(0), long(1)).to_string(),
        "spread_u64" => spread_u64(long(0), long(1), long(2)).to_string(),
        "add_literal_u64" => add_literal_u64(long(0)).to_string(),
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
