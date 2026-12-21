pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn inc(x: &mut Sample) {
    x.tag = x.tag.wrapping_add(1)
}

pub fn plus(input: u32) -> u32 {
    input + 1
}

pub fn subtract(x: &mut Sample) {
    x.tag = x.tag.wrapping_sub(1)
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 11, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [false, true] {
            let mut sample = Sample { tag: n, active: b };
            inc(&mut sample);
            let offset = std::panic::catch_unwind(|| plus(n))
                .map_or_else(|_| "null".to_string(), |v| v.to_string());
            println!("[{n},{b},{},{},{offset}]", sample.tag, sample.active);
        }
    }
}
