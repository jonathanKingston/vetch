#![forbid(unsafe_code)]

pub fn ascii(c: char) -> bool {
    c.is_ascii()
}

pub fn non_ascii(c: char) -> bool {
    !c.is_ascii()
}

pub fn letter(c: char) -> bool {
    c.is_ascii() && ('a' <= c && c <= 'z')
}

const EDGES: u128 = 0x8000_0001_8000_0001_8000_0001_8000_0001;
const ALL: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
const NONE: u128 = 0;
const SPARSE: u128 = 0x35f3_3eb3_1234_dead_beef_7171_9647_1287;

pub fn edges(c: char) -> bool {
    if c.is_ascii() {
        return EDGES & (1 << c as u128) != 0;
    }
    false
}

pub fn any_ascii(c: char) -> bool {
    if c.is_ascii() {
        ALL & (1 << c as u128) != 0
    } else {
        false
    }
}

pub fn empty(c: char) -> bool {
    if c.is_ascii() {
        return NONE & (1 << c as u128) != 0;
    }
    false
}

fn sparse(scalar: char) -> bool {
    if scalar.is_ascii() {
        return SPARSE & (1 << scalar as u128) != 0;
    }
    false
}

pub fn composed(c: char) -> bool {
    sparse(c) && !edges(c)
}

pub fn unguarded(c: char) -> bool {
    SPARSE & (1 << c as u128) != 0
}

pub fn reversed(c: char) -> bool {
    if !c.is_ascii() {
        return SPARSE & (1 << c as u128) != 0;
    }
    false
}

pub fn other_branch(c: char) -> bool {
    if c.is_ascii() {
        return SPARSE & (1 << c as u128) != 0;
    }
    c == 'λ'
}

pub fn borrowed(c: &char) -> bool {
    c.is_ascii()
}

pub fn reborrow(c: char) -> bool {
    let receiver = &c;
    receiver.is_ascii()
}

struct Other;

impl Other {
    fn is_ascii(c: &char) -> bool {
        !c.is_ascii()
    }
}

pub fn impostor(c: char) -> bool {
    Other::is_ascii(&c)
}

#[cfg(test)]
fn main() {
    use std::io::Write;
    let rows = (0..=char::MAX as u32)
        .filter_map(char::from_u32)
        .map(|c| {
            u8::from(ascii(c))
                | u8::from(non_ascii(c)) << 1
                | u8::from(letter(c)) << 2
                | u8::from(edges(c)) << 3
                | u8::from(any_ascii(c)) << 4
                | u8::from(empty(c)) << 5
                | u8::from(composed(c)) << 6
        })
        .collect::<Vec<_>>();
    std::io::stdout().write_all(&rows).unwrap();
}
