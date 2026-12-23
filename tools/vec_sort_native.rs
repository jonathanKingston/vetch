mod vec_sort;

use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        match fields.next().unwrap() {
            "sorted" => println!(
                "{:?}",
                vec_sort::sorted(fields.map(|v| v.parse().unwrap()).collect())
            ),
            "sorted_signed" => println!(
                "{:?}",
                vec_sort::sorted_signed(fields.map(|v| v.parse().unwrap()).collect())
            ),
            _ => panic!("unexpected Vec sort export"),
        }
    }
}
