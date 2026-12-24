mod decimal_step;

use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let n: u32 = line.unwrap().parse().unwrap();
        let d = decimal_step::decimal_step(n);
        assert_eq!((d.rest, d.ascii), (n / 10, 48 + n % 10));
        println!("{} {}", d.rest, d.ascii);
    }
}
