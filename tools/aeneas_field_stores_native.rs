mod aeneas_field_stores;

use aeneas_field_stores::{
    Pixel, Sample, copy_tag, exchange, flip, fresh, identity, ignore, plus, put, reload, reverse,
};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for x in [0, 1, 63, u32::MAX] {
        match panic::catch_unwind(|| plus(x)) {
            Ok(v) => println!("{v}"),
            Err(_) => println!("panic"),
        }
        for y in [0, 1, 63, u32::MAX] {
            let original = fresh(Pixel { x, y });
            let mut p = identity(Pixel { x, y });
            assert_eq!((p.x, p.y), (x, y));
            exchange(&mut p);
            assert_eq!((p.x, p.y), (original.x, original.y));
            println!("{},{}", p.x, p.y);
            reverse(&mut p);
            println!("{},{}", p.x, p.y);
            put(&mut p, y);
            println!("{},{}", p.x, p.y);
            let v = reload(Pixel { x, y }, y);
            assert_eq!(v, ignore(Pixel { x, y }, y));
            println!("{v}");
            for active in [true, false] {
                let mut a = Sample { tag: x, active };
                let b = Sample { tag: y, active };
                flip(&mut a);
                println!("{},{}", a.tag, a.active);
                copy_tag(&mut a, &b);
                println!("{},{},{},{}", a.tag, a.active, b.tag, b.active);
            }
        }
    }
}
