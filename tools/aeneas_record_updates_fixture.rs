include!("cli_equivalence/nested_fields.rs");

pub struct Pair {
    pub x: u32,
    pub y: u32,
}

pub fn update(v: &mut Pair, k: u32) {
    v.x = v.y;
    v.y = k;
}

pub fn reverse(v: &mut Pair, k: u32) {
    v.y = v.x;
    v.x = k;
}

#[cfg(sibling_oracle)]
fn main() {
    for x in [0, 1, 7, u32::MAX] {
        for y in [2, 17, u32::MAX - 1, u32::MAX] {
            for k in [0, 19, 2147483648, u32::MAX] {
                let mut a = Pair { x, y };
                let mut b = Pair { x, y };
                update(&mut a, k);
                reverse(&mut b, k);
                println!("[{x},{y},{k},{},{},{},{}]", a.x, a.y, b.x, b.y);
            }
        }
    }
}
