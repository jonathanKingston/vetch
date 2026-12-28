mod closures;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use closures::*;
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    let i = |index: usize| args[index].parse::<i32>().unwrap();
    match operation {
        "direct" => direct(u(0)).to_string(),
        "captured" => captured(u(0), u(1)).to_string(),
        "generic" => generic(u(0), u(1)).to_string(),
        "tally" => tally(u(0), u(1)).to_string(),
        "once" => once(i(0), i(1)).to_string(),
        "mapped" => mapped(u(0), u(1)).to_string(),
        "chained" => chained(u(0)).to_string(),
        "chained_closure" => chained_closure(u(0), u(1)).to_string(),
        "filtered" => filtered(u(0), u(1)).to_string(),
        "tests" => tests(i(0), i(1)).to_string(),
        "fallback" => fallback(i(0), i(1)).to_string(),
        "flag" => flag(u(0)).to_string(),
        "bumped" => bumped(u(0), u(1)).to_string(),
        "selected_bump" => selected_bump(u(0), u(1)).to_string(),
        "running" => running(u(0), u(1)).to_string(),
        "tally_fields" => tally_fields(u(0), u(1)).to_string(),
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
