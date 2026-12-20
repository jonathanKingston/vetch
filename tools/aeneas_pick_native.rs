#[path = "pick.rs"]
mod pick;

use pick::{Pick, either};
use std::io::{self, BufRead};

fn main() {
    for row in io::stdin().lock().lines() {
        let row = row.unwrap();
        let (n, flag) = row.split_once(' ').unwrap();
        match either(n.parse().unwrap(), flag.parse().unwrap()) {
            Pick::One(x) => println!(r#"{{"$tag":"One","_0":{x}}}"#),
            Pick::Two { left, right } => {
                println!(r#"{{"$tag":"Two","left":{left},"right":{right}}}"#)
            }
            Pick::Neither => println!(r#"{{"$tag":"Neither"}}"#),
        }
    }
}
