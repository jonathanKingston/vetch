mod char_loops;
mod collections;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use collections::*;
    if let Some(name) = operation.strip_prefix("chars/") {
        // Decimal scalar values can carry tabs, line breaks and NUL.
        let text: String = args[0].split(',').filter(|s| !s.is_empty())
            .map(|n| char::from_u32(n.parse().unwrap()).unwrap()).collect();
        let scalar = |ch: char| (ch as u32).to_string();
        let optional = |ch: Option<char>| ch.map(scalar).unwrap_or_else(|| "null".into());
        return match name {
            "count_native" => char_loops::count_native(&text).to_string(),
            "count_small" => char_loops::count_small(&text).to_string(),
            "code_points" => format!("{:?}", char_loops::code_points(&text)),
            "sum" => char_loops::sum(&text).to_string(),
            "digest" => char_loops::digest(&text).to_string(),
            "line_breaks" => char_loops::line_breaks(&text).to_string(),
            "hand_signs" => char_loops::hand_signs(&text).to_string(),
            "balance" => char_loops::balance(&text).to_string(),
            "first" => optional(char_loops::first(&text)),
            "last" => optional(char_loops::last(&text)),
            "has_first" => char_loops::has_first(&text).to_string(),
            "missing_last" => char_loops::missing_last(&text).to_string(),
            "first_or_question" => scalar(char_loops::first_or_question(&text)),
            "require_first" => scalar(char_loops::require_first(&text)),
            "last_code" => char_loops::last_code(&text).to_string(),
            "classify_first" => char_loops::classify_first(&text).to_string(),
            "ends_with_marker" => char_loops::ends_with_marker(&text).to_string(),
            "starts_with_digit" => char_loops::starts_with_digit(&text).to_string(),
            "first_is_astral" => char_loops::first_is_astral(&text).to_string(),
            "last_or_blank" => scalar(char_loops::last_or_blank(&text)),
            "last_or_missing_is_x" => char_loops::last_or_missing_is_x(&text).to_string(),
            _ => unreachable!("unknown char loop"),
        };
    }
    let u = |index: usize| args[index].parse::<u32>().unwrap();
    let b = |index: usize| args[index] == "true";
    let list = |index: usize| -> Vec<u32> {
        args[index].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect()
    };
    let json = |text: String| format!("{text:?}");
    match operation {
        "byte_length" => byte_length(args[0]).to_string(),
        "greet" => json(greet(args[0], b(1))),
        "two_lines" => json(two_lines(args[0], args[1], b(2))),
        "copies" => json(copies(args[0])),
        "same" => same(args[0], args[1]).to_string(),
        "different" => different(args[0], args[1]).to_string(),
        "mentions" => mentions(args[0], args[1]).to_string(),
        "evens" => format!("{:?}", evens(u(0))),
        "total" => total(&list(0)).to_string(),
        "weighted_slice" => weighted_slice(&list(0)).to_string(),
        "indexed" => indexed(&list(0), u(1)).to_string(),
        "pop_twice" => pop_twice(u(0), u(1)).to_string(),
        "char_digest" => char_digest(args[0]).to_string(),
        "without_spaces" => json(without_spaces(args[0])),
        "low_bytes" => format!("{:?}", low_bytes(args[0])),
        "shout" => json(shout(args[0])),
        "opens_with" => opens_with(args[0], args[1]).to_string(),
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
