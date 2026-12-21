mod std_methods;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use std_methods::*;
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    let i = |index: usize| args[index].parse::<i32>().unwrap();
    let b = |index: usize| args[index].parse::<bool>().unwrap();
    match operation {
        "copy_is_independent" => copy_is_independent(u(0), i(1)).to_string(),
        "clone_then_mutate" => clone_then_mutate(u(0)).to_string(),
        "points_equal" => points_equal(u(0), i(1), u(2), i(3)).to_string(),
        "points_differ" => points_differ(u(0), u(1)).to_string(),
        "tagged_equal" => tagged_equal(u(0), u(1), b(2)).to_string(),
        "default_point" => default_point(u(0)).to_string(),
        "min_u32" => min_u32(u(0), u(1)).to_string(),
        "max_i32" => max_i32(i(0), i(1)).to_string(),
        "clamp_u32" => clamp_u32(u(0), u(1), u(2)).to_string(),
        "pow_u32" => pow_u32(u(0), u(1)).to_string(),
        "pow_i32" => pow_i32(i(0), u(1)).to_string(),
        "abs_i32" => abs_i32(i(0)).to_string(),
        "unsigned_abs_i32" => unsigned_abs_i32(i(0)).to_string(),
        "abs_diff_u32" => abs_diff_u32(u(0), u(1)).to_string(),
        "abs_diff_i32" => abs_diff_i32(i(0), i(1)).to_string(),
        "signum_i32" => signum_i32(i(0)).to_string(),
        "saturating_u32" => saturating_u32(u(0), u(1)).to_string(),
        "saturating_i32" => saturating_i32(i(0), i(1)).to_string(),
        "bit_counts" => bit_counts(u(0)).to_string(),
        "signed_bit_counts" => signed_bit_counts(i(0)).to_string(),
        "power_of_two" => power_of_two(u(0)).to_string(),
        "rotate" => rotate(u(0), u(1)).to_string(),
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
