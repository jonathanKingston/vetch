mod u8_ops;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use u8_ops::*;
    let byte = |index: usize| args[index].parse::<u8>().unwrap();
    let word = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "id_u8" => id_u8(byte(0)).to_string(),
        "widen_u8" => widen_u8(byte(0)).to_string(),
        "narrow_u32" => narrow_u32(word(0)).to_string(),
        "less_u8" => less_u8(byte(0), byte(1)).to_string(),
        "at_most_u8" => at_most_u8(byte(0), byte(1)).to_string(),
        "same_u8" => same_u8(byte(0), byte(1)).to_string(),
        "larger_u8" => larger_u8(byte(0), byte(1)).to_string(),
        "add_u8" => add_u8(byte(0), byte(1)).to_string(),
        "sub_u8" => sub_u8(byte(0), byte(1)).to_string(),
        "mul_u8" => mul_u8(byte(0), byte(1)).to_string(),
        "div_u8" => div_u8(byte(0), byte(1)).to_string(),
        "rem_u8" => rem_u8(byte(0), byte(1)).to_string(),
        "spread_u8" => spread_u8(byte(0), byte(1), byte(2)).to_string(),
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
