mod const_items;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use const_items::*;
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "capped" => capped(unsigned(0)).to_string(),
        "doubled" => doubled(unsigned(0)).to_string(),
        "enabled" => enabled(args[0].parse().unwrap()).to_string(),
        "scaled" => format!("{:?}", scaled(args[0].parse().unwrap())),
        "shifted" => shifted(args[0].parse().unwrap()).to_string(),
        "masked" => masked(unsigned(0)).to_string(),
        "tier" => tier(unsigned(0)).to_string(),
        "max_distance" => max_distance(unsigned(0)).to_string(),
        "bit_index" => bit_index(unsigned(0)).to_string(),
        "byte_limit" => byte_limit(args[0].parse().unwrap()).to_string(),
        "long_limit" => long_limit(args[0].parse().unwrap()).to_string(),
        "bit_width" => bit_width(args[0].parse().unwrap()).to_string(),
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
