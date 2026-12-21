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
        .map(|c| u8::from(ascii(c)) | u8::from(non_ascii(c)) << 1 | u8::from(letter(c)) << 2)
        .collect::<Vec<_>>();
    std::io::stdout().write_all(&rows).unwrap();
}
