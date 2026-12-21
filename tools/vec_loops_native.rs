mod vec_loops;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use vec_loops::*;
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "in_stock" => format!("{:?}", in_stock(args[0], args[1], u(2))),
        "total_qty" => total_qty(args[0], u(1)).to_string(),
        "name_bytes" => name_bytes(args[0], args[1]).to_string(),
        "grid_sum" => grid_sum(u(0), u(1)).to_string(),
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
