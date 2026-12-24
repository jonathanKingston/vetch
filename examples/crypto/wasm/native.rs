// Each line is a public fixture. Hex parsing and printing are outside the timer.
use std::{hint::black_box, io, time::Instant};

fn decode(s: &str) -> Vec<u8> {
    s.as_bytes()
        .chunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn main() {
    for line in io::stdin().lines() {
        let line = line.unwrap();
        let mut fields = line.split(':');
        let n: usize = fields.next().unwrap().parse().unwrap();
        let key = fields.next().filter(|s| *s != "-").map(decode);
        let data = decode(fields.next().unwrap());
        let one = || match &key {
            None => upstream::sha256(black_box(&data)),
            Some(k) => upstream::hmac256(black_box(k), black_box(&data)),
        };
        if n == 0 {
            for byte in one() {
                print!("{byte:02x}");
            }
            println!();
        } else {
            for _ in 0..8 {
                let start = Instant::now();
                for _ in 0..n {
                    black_box(one());
                }
                print!("{} ", start.elapsed().as_secs_f64() * 1e6 / n as f64);
            }
            println!();
        }
    }
}
