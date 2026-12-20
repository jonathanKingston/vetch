// Exercise the original three public wrappers, including the full word ranges.
#[allow(dead_code)]
mod generics;

fn main() {
    for first in [false, true] {
        for x in [0, 1, 1 << 31, u32::MAX - 1, u32::MAX] {
            for y in [0, 1, 1 << 31, u32::MAX - 1, u32::MAX] {
                let result = generics::pick_u32(first, x, y);
                println!(r#"["pick_u32",{first},{x},{y},{result}]"#);
            }
        }
        for x in [false, true] {
            for y in [false, true] {
                let result = generics::pick_bool(first, x, y);
                println!(r#"["pick_bool",{first},{x},{y},{result}]"#);
            }
        }
        for x in [i32::MIN, -1, 0, 1, i32::MAX] {
            for y in [i32::MIN, -1, 0, 1, i32::MAX] {
                let result = generics::pick_i32(first, x, y);
                println!(r#"["pick_i32",{first},{x},{y},{result}]"#);
            }
        }
    }
}
