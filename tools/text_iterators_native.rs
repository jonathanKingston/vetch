mod text_iterators;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use text_iterators::*;
    let json = |text: String| format!("{text:?}");
    match operation {
        "piece_count" => piece_count(args[0], args[1]).to_string(),
        "longest_piece" => json(longest_piece(args[0], args[1])),
        "words" => format!("{:?}", words(args[0])),
        "byte_sum" => byte_sum(args[0]).to_string(),
        "high_bytes" => high_bytes(args[0]).to_string(),
        "owned_len" => owned_len(args[0]).to_string(),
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
