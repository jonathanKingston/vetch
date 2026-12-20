include!("values.rs");

pub fn plus(input: u32) -> u32 {
    input + 1
}

#[cfg(offset_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 11, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [false, true] {
            let offset = std::panic::catch_unwind(|| plus(n))
                .map_or_else(|_| "null".to_string(), |v| v.to_string());
            let row = || Some(Sample { tag: n, active: b });
            println!(
                "{n} {b} {} {} {} {} {} {offset}",
                opt(row()),
                enabled(row()),
                build(n, b).is_some(),
                opt(build(n, b)),
                enabled(build(n, b))
            );
        }
    }
}
