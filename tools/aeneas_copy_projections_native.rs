// Exercise the real public scalar wrappers around a private generic product.
#[allow(dead_code)]
mod generics;

fn main() {
    let words = [0, 1, 1 << 31, u32::MAX - 1, u32::MAX];
    for a in words {
        for b in words {
            let result = generics::swapped_left(a, b);
            println!(r#"["swapped_left",{a},{b},{result}]"#);
        }
    }
    for a in [false, true] {
        for b in [false, true] {
            let result = generics::swapped_flag(a, b);
            println!(r#"["swapped_flag",{a},{b},{result}]"#);
        }
    }
}
