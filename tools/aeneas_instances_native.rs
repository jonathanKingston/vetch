// Invoke the unchanged recursive wrapper with overflow checking enabled.
#[allow(dead_code)]
mod generics;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for side in [
        0_u32,
        1,
        2,
        17,
        65536,
        u32::MAX / 6,
        u32::MAX / 3 - 1,
        u32::MAX / 3,
        u32::MAX / 2,
        1 << 31,
        u32::MAX - 1,
        u32::MAX,
    ] {
        for times in [0_u32, 1, 2, 3, 8, 33, 128, 2000] {
            match std::panic::catch_unwind(|| generics::repeated(side, times)) {
                Ok(value) => println!("[{side},{times},{value}]"),
                Err(_) => println!("[{side},{times},null]"),
            }
        }
    }
}
