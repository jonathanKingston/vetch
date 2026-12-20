// `String`, `&str`, `Vec<T>` and `&[T]` at the export boundary of a default
// module, and the String/Vec methods the emitter lowers. A crate that names
// these types switches to the owned collection subset by itself.

pub fn byte_length(text: &str) -> u32 {
    text.len() as u32
}

pub fn greet(name: &str, excited: bool) -> String {
    let mut out = String::new();
    out.push_str("hello, ");
    out.push_str(name);
    if excited {
        out += "!";
    }
    out
}

pub struct Log {
    pub text: String,
    pub lines: u32,
}

fn record(log: &mut Log, line: &str) {
    if log.lines > 0 {
        log.text.push_str("\n");
    }
    log.text.push_str(line);
    log.lines += 1;
}

pub fn two_lines(first: &str, second: &str, keep: bool) -> String {
    let mut log = Log { text: String::new(), lines: 0 };
    record(&mut log, first);
    record(&mut log, second);
    let mut text = log.text;
    if !keep {
        text.clear();
    }
    text
}

pub fn copies(text: &str) -> String {
    let owned = text.to_string();
    let again = owned.clone();
    let third = text.to_owned();
    again + &third
}

pub fn same(left: &str, right: &str) -> bool {
    left == right
}

pub fn different(left: &str, right: &str) -> bool {
    left.to_string() != right.to_string()
}

pub fn mentions(text: &str, needle: &str) -> u32 {
    let mut flags = 0;
    if text.contains(needle) {
        flags += 1;
    }
    if text.starts_with(needle) {
        flags += 2;
    }
    if text.ends_with(needle) {
        flags += 4;
    }
    flags
}

pub fn evens(count: u32) -> Vec<u32> {
    let mut items = Vec::new();
    for value in 0..count {
        items.push(value * 2);
    }
    items
}

pub fn total(items: &Vec<u32>) -> u32 {
    let mut sum = 0;
    for item in items {
        sum += *item;
    }
    sum
}

pub fn weighted_slice(items: &[u32]) -> u32 {
    let mut sum = 0;
    for (index, item) in items.iter().enumerate() {
        sum += *item * index as u32;
    }
    sum + items.len() as u32
}

pub fn indexed(items: &[u32], index: u32) -> u32 {
    items[index as usize]
}

pub fn pop_twice(a: u32, b: u32) -> u32 {
    let mut items = Vec::new();
    items.push(a);
    items.push(b);
    let mut sum = 0;
    while let Some(item) = items.pop() {
        sum = sum * 10 + item;
    }
    match items.pop() {
        Some(_) => 1,
        None => sum,
    }
}

pub fn char_digest(text: &str) -> u32 {
    let mut digest = 0u32;
    for (index, c) in text.chars().enumerate() {
        if c == 'a' || c > '\u{ffff}' {
            digest = digest.wrapping_mul(31).wrapping_add(index as u32);
        }
        digest = digest.wrapping_add(c as u32);
    }
    digest
}

pub fn without_spaces(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        if c != ' ' {
            out.push(c);
        }
    }
    out
}

pub fn low_bytes(text: &str) -> Vec<u32> {
    let mut out = Vec::new();
    for c in text.chars() {
        let byte = c as u8;
        out.push(byte as u32);
    }
    out
}

fn nonempty(text: &str) -> Option<String> {
    if text.is_empty() { None } else { Some(text.to_string()) }
}

// Option combinators with closures over owned text.
pub fn shout(text: &str) -> String {
    nonempty(text)
        .map(|t| t + "!")
        .unwrap_or_else(|| "empty".to_string())
}

pub fn opens_with(text: &str, prefix: &str) -> bool {
    nonempty(text).is_some_and(|t| t.starts_with(prefix))
}
