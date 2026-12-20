// The result is read from the receiver after the store.
pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub fn add_one(v: &mut Pixel) -> u32 {
    v.x += 1;
    v.x
}

pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn toggle(x: &mut Sample, b: bool) -> bool {
    x.active = b;
    x.active
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, 11, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [false, true] {
            let mut sample = Sample { tag: n, active: !b };
            let mut pixel = Pixel { x: n, y: !n };
            let answer = toggle(&mut sample, b);
            let increment =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| add_one(&mut pixel)))
                    .map_or_else(|_| "null".to_string(), |v| v.to_string());
            println!(
                "[{n},{b},{answer},{},{},{increment},{},{}]",
                sample.tag, sample.active, pixel.x, pixel.y
            );
        }
    }
}
