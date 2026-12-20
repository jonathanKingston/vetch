// Execute both original roots with disjoint Rust borrows.
include!("mixed_borrowed_writes.rs");

fn main() {
    for seed in [
        vec![],
        vec![false],
        vec![true],
        vec![false, true],
        vec![true, false],
    ] {
        for n in [false, true] {
            let mut v = seed.clone();
            put(&mut v, n);
            println!("{v:?}");
        }
    }
    for tag in [0, 1, 63, u32::MAX] {
        for active in [false, true] {
            for source in [0, 1, 63, u32::MAX] {
                let mut x = Sample { tag, active };
                let y = Sample {
                    tag: source,
                    active: !active,
                };
                addr(&mut x, &y);
                println!("[{},{},{},{}]", x.tag, x.active, y.tag, y.active);
            }
        }
    }
}
