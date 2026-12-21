pub struct Pixel {
    pub x: i32,
}

pub fn set(v: &mut Pixel, k: i32) {
    v.x = k;
}

// A functional record constructor alone is insufficient for mutable admission.
pub fn owned(mut v: Pixel, k: i32) -> Pixel {
    v.x = k;
    v
}

pub fn ignore(_v: &mut Pixel, _k: i32) {}

#[cfg(signed_oracle)]
fn main() {
    let values = [i32::MIN, -65536, -1, 0, 1, 255, 65536, i32::MAX];
    for x in values {
        for k in values {
            let mut p = Pixel { x };
            set(&mut p, k);
            println!("[{x},{k},{}]", p.x);
        }
    }
}
