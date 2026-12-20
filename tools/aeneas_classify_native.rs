#[path = "pick.rs"]
mod pick;

use pick::{Pick, classify};
use std::io::{self, BufRead};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for row in io::stdin().lock().lines() {
        let values: Vec<u32> = row
            .unwrap()
            .split_whitespace()
            .map(|x| x.parse().unwrap())
            .collect();
        let input = match values.as_slice() {
            [0, n, _] => Pick::One(*n),
            [1, left, right] => Pick::Two {
                left: *left,
                right: *right,
            },
            [2, _, _] => Pick::Neither,
            _ => panic!("invalid native row"),
        };
        match panic::catch_unwind(|| classify(input)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("panic"),
        }
    }
}
