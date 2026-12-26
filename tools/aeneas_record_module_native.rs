// Use the exact source selected by the inventory, including its non-Copy record.
mod subject {
    include!("example.rs");
}

use std::panic::{UnwindSafe, catch_unwind};
use subject::*;

fn row(tag: u32, active: bool) -> Sample {
    Sample { tag, active }
}

fn checked(f: impl FnOnce() -> u32 + UnwindSafe) {
    match catch_unwind(f) {
        Ok(n) => println!("{n}"),
        Err(_) => println!("panic"),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 1 << 31, u32::MAX] {
        for k in [0, 1, u32::MAX] {
            checked(|| one(row(n, true), row(k, false)));
            checked(|| by_ref(&row(n, false), k));
            checked(|| flag(Ok(n), k));
            println!("{}", flag(Err(n != 0), k));
        }
        for b in [false, true] {
            let mut x = row(n, b);
            flip(&mut x);
            println!("{} {}", x.tag, x.active);
            let bit = toggle(&mut x, b);
            println!("{bit} {} {}", x.tag, x.active);
            inc(&mut x);
            println!("{} {}", x.tag, x.active);
            addr(&mut x, &row(n, !b));
            println!("{} {}", x.tag, x.active);
            let built = build(n, b);
            match &built {
                Some(v) => println!("{} {}", v.tag, v.active),
                None => println!("none"),
            }
            println!("{}", opt(built));
            let mut rows = vec![x];
            add(&mut rows, n);
            println!(
                "{} {} {} {} {}",
                rows.len(),
                rows[0].tag,
                rows[0].active,
                rows[1].tag,
                rows[1].active
            );
            println!("{}", tags(rows));
        }
        println!("{}", check(Err(n)));
    }
    println!("{}", check(Ok(())));
    checked(|| tags(vec![]));
    for a in [None, Some(true), Some(false)] {
        for b in [None, Some(true), Some(false)] {
            println!("{}", either(a, b));
        }
    }
}
