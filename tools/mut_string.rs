// JavaScript callers supply a writable { value: string } for &mut String.
// Rust callers borrow their original String; an owned clone stays independent.
pub fn append(text: &mut String, suffix: &str, reset: bool) {
    if reset {
        text.clear();
    }
    text.push_str(suffix);
    text.push('!');
    *text += ".";
}

pub fn decorate(mut text: String, suffix: &str, reset: bool) -> String {
    let snapshot = text.clone();
    append(&mut text, suffix, reset);
    append(&mut text, &snapshot, false);
    text
}
