//! Keep the original direct append and a separate checked mutable helper.
include!("../collections.rs");
include!("mutable_fields.rs");

fn double(value: &mut u32) {
    *value *= 2;
}

pub fn doubled_slots(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for value in 0..count {
        items.push(value);
        double(&mut items[value as usize]);
    }
    items
}

pub fn indices(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for i in 0..count {
        items.push(i);
    }
    items
}

pub fn scale_left(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for i in 0..count {
        items.push(3 * i);
    }
    items
}

pub fn squares(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for i in 0..count {
        items.push(i * i);
    }
    items
}

pub fn with_count(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for i in 0..count {
        items.push(i + count);
    }
    items
}

pub fn down_from_three(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for i in 0..count {
        items.push(3 - i);
    }
    items
}

pub fn plain(a: u32, b: u32) -> u32 {
    a + b
}

#[cfg(native_oracle)]
fn main() {
    use std::panic::{catch_unwind, set_hook};
    set_hook(Box::new(|_| {}));
    let generators: [(&str, fn(u32) -> Vec<u32>); 7] = [
        ("evens", evens),
        ("doubled_slots", doubled_slots),
        ("indices", indices),
        ("scale_left", scale_left),
        ("squares", squares),
        ("with_count", with_count),
        ("down_from_three", down_from_three),
    ];
    for (name, generate) in generators {
        for n in [0, 1, 2, 4, 5, 31, 257, 2048] {
            let result = catch_unwind(|| generate(n))
                .map_or_else(|_| String::from("\"panic\""), |xs| format!("{xs:?}"));
            println!("[\"{name}\",[{n}],{result}]");
        }
    }
    let max = u32::MAX;
    for (a, b) in [
        (0, 0),
        (1, 2),
        (2, 1),
        (max, 0),
        (max, 1),
        (0, max),
        (5, 429496729),
        (6, 429496729),
        (0, 429496730),
    ] {
        let result = catch_unwind(|| pop_twice(a, b))
            .map_or_else(|_| String::from("\"panic\""), |n| n.to_string());
        println!("[\"pop_twice\",[{a},{b}],{result}]");
    }
}
