include!("mixed_reads.rs");
include!("bool_vectors.rs");

#[cfg(mixed_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 17, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [true, false] {
            let before = moved(vec![!b]);
            let mut after = before.clone();
            put(&mut after, b);
            let packed = pack(before.clone(), b);
            let next = std::panic::catch_unwind(|| plus(n))
                .map_or_else(|_| "null".to_owned(), |x| x.to_string());
            println!("[{n},{b},{before:?},{after:?},{packed:?},{next}]");
        }
    }
}
