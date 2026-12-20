// The compiler receives only the original two-export module.
include!("mixed_result_reads.rs");

fn observe(f: impl FnOnce() -> u32 + std::panic::UnwindSafe) {
    match std::panic::catch_unwind(f) {
        Ok(value) => println!("{value}"),
        Err(_) => println!("panic"),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for v in [vec![], vec![4], vec![u32::MAX, 0], vec![5, 8, 13]] {
        for i in [0, 1, 2, u32::MAX] {
            observe(|| at(&v, i));
        }
    }
    for k in [0, 2, u32::MAX] {
        for value in [0, 1, 17, u32::MAX] {
            observe(|| flag(Ok(value), k));
        }
        for error in [false, true] {
            observe(|| flag(Err(error), k));
        }
    }
}
