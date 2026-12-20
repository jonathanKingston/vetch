include!("record_vectors/values.rs");
include!("mixed_reads.rs");

#[cfg(mixed_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 17, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [true, false] {
            let mut rows = Vec::new();
            add(&mut rows, n);
            let next = std::panic::catch_unwind(|| plus(n))
                .map_or_else(|_| "null".to_owned(), |x| x.to_string());
            add_flag(&mut rows, b);
            println!(
                "[{n},{b},{},{},{},{},{next}]",
                rows[0].tag, rows[0].active, rows[1].tag, rows[1].active
            );
        }
    }
}
