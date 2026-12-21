// Compile existing vector reads and independent offsets in one crate.
include!("vector_index.rs");
include!("../aeneas_text_moves.rs");

#[cfg(mixed_reads_oracle)]
use std::panic;

#[cfg(mixed_reads_oracle)]
fn row(f: impl FnOnce() -> u32 + panic::UnwindSafe) {
    match panic::catch_unwind(f) {
        Ok(result) => println!("{result}"),
        Err(_) => println!("panic"),
    }
}

#[cfg(mixed_reads_oracle)]
fn main() {
    panic::set_hook(Box::new(|_| {}));
    for v in [vec![], vec![4], vec![u32::MAX, 0], vec![5, 8, 13]] {
        for i in [0, 1, 2, u32::MAX] {
            row(|| lookup(v.clone(), i));
            row(|| at(&v, i));
        }
    }
    for n in [0, 1, 2, u32::MAX - 1, u32::MAX] {
        row(|| plus(n));
        row(|| minus(n));
    }
}
