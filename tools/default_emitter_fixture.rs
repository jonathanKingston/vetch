//! Rust sources whose default-emitter (llbc-emit-js) output the generic Lean
//! checker certifies against Aeneas (tools/certify_aeneas_units.py). The
//! default emitter compiles every function of a crate, so this file holds only
//! what it accepts.
pub fn pick(flag: bool, a: u32, b: u32) -> u32 {
    if flag { a + 1 } else { b - 1 }
}
pub fn clamp(value: u32, limit: u32) -> u32 {
    if value > limit { limit } else { value }
}
pub fn rotate(mut n: u32, mut a: u32, mut b: u32) -> u32 {
    while n > 0 {
        let saved = a;
        a = b;
        b = saved;
        n -= 1;
    }
    a
}
pub fn captured(mut n: u32, value: u32) {
    while n > 0 {
        let _unused = value + 1;
        n -= 1;
    }
}
pub fn flip(mut n: u32, mut flag: bool) -> bool {
    while n > 0 {
        flag = !flag;
        n -= 1;
    }
    flag
}
pub fn classify(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        value = match value {
            0 => 1,
            1 => 2,
            _ => 0,
        };
        n -= 1;
    }
    value
}
fn bump(value: u32) -> u32 {
    value + 1
}
pub fn calls(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        value = bump(value);
        n -= 1;
    }
    value
}
pub fn nested(mut n: u32, repeats: u32, value: u32) {
    while n > 0 {
        let mut inner = repeats;
        while inner > 0 {
            let _unused = value + 1;
            inner -= 1;
        }
        n -= 1;
    }
}
