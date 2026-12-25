fn pack(value: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(value));
    out
}

fn pack_twice(value: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(value));
    out.push(String::from(value));
    out
}

fn relay(value: &str) -> Vec<String> {
    pack(value)
}

pub fn single(value: &str) -> Vec<String> {
    relay(value)
}
pub fn again(value: &str) -> Vec<String> {
    pack(value)
}
pub fn twice(value: &str) -> Vec<String> {
    pack_twice(value)
}

pub fn keep_word(value: u32) -> u32 {
    value
}

#[cfg(native_oracle)]
fn main() {
    let bytes = |v: Vec<String>| v.into_iter().map(String::into_bytes).collect::<Vec<_>>();
    for a in ["", "abc", "é", "e\u{301}", "a\0b", "日🌳\u{10ffff}"] {
        println!(
            "[{:?},{:?},{:?},{:?}]",
            [a.as_bytes()],
            bytes(single(a)),
            bytes(again(a)),
            bytes(twice(a))
        );
    }
}
