//! These entry points run unchanged through native Rust and both LLBC targets.
include!("mutable_slot.rs");
include!("mutable_fields.rs");

pub fn sum_words(items: &[u32]) -> u32 {
    let mut total = 0;
    for item in items {
        total += *item;
    }
    total
}

pub fn word_count(items: &[u32]) -> u32 {
    items.len() as u32
}

pub fn signed_count(items: &[i32]) -> u32 {
    items.len() as u32
}

pub fn signed_at(items: &[i32], index: u32) -> i32 {
    items[index as usize]
}

pub fn put(v: &mut Vec<u32>, i: u32, x: u32) {
    v[i as usize] = x;
}

pub fn unused(v: &mut Vec<u32>, i: u32) -> u32 {
    let _ = &mut v[i as usize];
    77
}

pub fn reborrow(v: &mut Vec<u32>, i: u32, x: u32) -> u32 {
    let item = &mut v[i as usize];
    let again = &mut *item;
    *again += x;
    *item
}

pub fn later(v: &mut Vec<u32>, i: u32, j: u32) {
    v[i as usize] = 7;
    v[j as usize] += 1;
}

pub fn copy_to_first(v: &mut Vec<u32>, i: u32) {
    v[0] = v[i as usize];
}

pub fn write_then_read(v: &mut Vec<u32>, i: u32, j: u32, x: u32) -> u32 {
    v[i as usize] = x;
    v[j as usize]
}

pub fn two_updates(v: &mut Vec<u32>, i: u32) -> u32 {
    let slot = &mut v[i as usize];
    *slot -= 1;
    *slot *= 2;
    let shared = &*slot;
    *shared
}

fn change(item: &mut u32, x: u32) {
    *item += x;
}

pub fn previous(v: &mut Vec<u32>, i: u32, x: u32) -> u32 {
    let item = &mut v[i as usize];
    let before = *item;
    change(item, x);
    before
}

pub fn read_after_call(v: &mut Vec<u32>, i: u32) -> u32 {
    change(&mut v[i as usize], 7);
    v[i as usize]
}

pub fn rhs_first(v: &mut Vec<u32>, i: u32, x: u32) {
    v[i as usize] = x + 1;
}

pub fn flag(v: &mut Vec<bool>, i: u32, x: bool) -> bool {
    let slot = &mut v[i as usize];
    let before = *slot;
    *slot = x;
    before
}

pub fn signed(v: &mut Vec<i32>, i: u32, x: i32) -> i32 {
    let slot = &mut v[i as usize];
    let before = *slot;
    *slot = x;
    before
}

pub fn real(v: &mut Vec<f64>, i: u32, x: f64) -> f64 {
    let slot = &mut v[i as usize];
    let before = *slot;
    *slot = x;
    before
}

pub fn byte_list(x: u32) -> Vec<u8> {
    vec![0, x as u8, 255]
}

pub fn byte_repeat(x: u8, count: u32) -> Vec<u8> {
    vec![x; count as usize]
}

pub fn wrapped_repeat(a: u32, b: u32) -> Vec<u32> {
    vec![b.wrapping_mul(a); 2]
}

#[cfg(native_oracle)]
fn main() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    std::panic::set_hook(Box::new(|_| {}));

    // Vector contents are part of the result even when Rust panics.
    macro_rules! run {
        ($name:ident, $input:expr, $($arg:expr),+) => {{
            let mut v = $input.clone();
            let output = catch_unwind(AssertUnwindSafe(|| $name(&mut v, $($arg),+)));
            let value = match output {
                Ok(x) => format!("{x:?}"),
                Err(_) => String::from("\"panic\""),
            };
            println!("[\"{}\",{:?},[{}],{},{v:?}]", stringify!($name), $input,
                [$(format!("{:?}", $arg)),+].join(","),
                if value == "()" { "null" } else { &value });
        }};
    }
    for a in [0, 1, 255, 256, 65537, u32::MAX] {
        println!("[\"byte_list\",{a},[],{:?},{a}]", byte_list(a));
        for b in [0, 1, 65536, u32::MAX] {
            println!(
                "[\"wrapped_repeat\",{a},[{b}],{:?},{a}]",
                wrapped_repeat(a, b)
            );
        }
    }
    for x in [0, 128, 255] {
        for n in [0, 1, 3, 256] {
            println!("[\"byte_repeat\",{x},[{n}],{:?},{x}]", byte_repeat(x, n));
        }
    }
    for a in [0, 42, u32::MAX] {
        for b in [0, 2, u32::MAX - 1, u32::MAX] {
            let result = catch_unwind(|| rebound(a, b))
                .map_or_else(|_| String::from("\"panic\""), |x| x.to_string());
            println!("[\"rebound\",{a},[{b}],{result},{a}]");
        }
    }
    for a in ["", "A", "λ程"] {
        for b in ["", "B", "🦀"] {
            let result = append(a, b);
            println!("[\"append\",{a:?},[{b:?}],{result:?},{a:?}]");
        }
    }
    for input in [vec![], vec![1, 2, 3], vec![0, u32::MAX], vec![u32::MAX, 1]] {
        let sum = catch_unwind(|| sum_words(&input))
            .map_or_else(|_| String::from("\"panic\""), |n| n.to_string());
        println!("[\"sum_words\",{input:?},[],{sum},{input:?}]");
        println!(
            "[\"word_count\",{input:?},[],{},{input:?}]",
            word_count(&input)
        );
    }
    for input in [vec![], vec![-1], vec![i32::MIN, i32::MAX]] {
        println!(
            "[\"signed_count\",{input:?},[],{},{input:?}]",
            signed_count(&input)
        );
        for i in [0, 1, u32::MAX] {
            run!(signed_at, input, i);
        }
    }
    for input in [vec![], vec![0], vec![3, u32::MAX], vec![u32::MAX, 5]] {
        for i in [0, 1, u32::MAX] {
            run!(put, input, i, 11);
            run!(unused, input, i);
            run!(copy_to_first, input, i);
            run!(two_updates, input, i);
            run!(read_after_call, input, i);
            for x in [1, u32::MAX] {
                run!(reborrow, input, i, x);
                run!(previous, input, i, x);
                run!(rhs_first, input, i, x);
            }
            for j in [0, 1, 2] {
                run!(later, input, i, j);
                run!(write_then_read, input, i, j, u32::MAX);
            }
        }
    }
    for bytes in [vec![], vec![7, 254], vec![0, 255]] {
        for i in [0, 1, 2, u32::MAX] {
            for write in [false, true] {
                run!(bump, bytes, i, write);
            }
        }
    }
    for i in [0, 1, 2] {
        run!(flag, vec![true, false], i, false);
        run!(signed, vec![i32::MIN, 0], i, i32::MAX);
        run!(real, vec![-0.0, 0.25], i, -9.125);
    }
}
