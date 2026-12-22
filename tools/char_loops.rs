// Keep this fixture independent of alloc::String. Str metadata and the
// Iterator::count implementation must also resolve in borrowed-only modules.
pub fn count_native(text: &str) -> usize {
    text.chars().count()
}

pub fn count_small(text: &str) -> u32 {
    text.chars().count() as u32
}

pub fn code_points(text: &str) -> Vec<u32> {
    let mut out = Vec::new();
    for ch in text.chars() {
        out.push(ch as u32)
    }
    out
}

pub fn sum(text: &str) -> u32 {
    let mut n = 0;
    for ch in text.chars() {
        n += ch as u32;
    }
    n
}

pub fn digest(text: &str) -> u32 {
    let mut n = 7;
    for ch in text.chars() {
        n = n * 31 + ch as u32;
    }
    n
}

pub fn line_breaks(text: &str) -> u32 {
    let mut n = 0;
    for ch in text.chars() {
        if matches!(ch, '\r' | '\n' | '\u{2028}' | '\u{2029}') {
            n += 1;
        }
    }
    n
}

pub fn hand_signs(text: &str) -> u32 {
    let mut n = 0;
    for ch in text.chars() {
        if matches!(ch, '👊'..='👐') {
            n += 1;
        }
    }
    n
}

pub fn balance(text: &str) -> u32 {
    let mut n = 0;
    for ch in text.chars() {
        match ch {
            '+' | '✓' => n += 1,
            '-' | '✗' => n -= 1,
            _ => {}
        }
    }
    n
}

// One observation of a fresh iterator. A returned char owns one scalar.
pub fn first(text: &str) -> Option<char> {
    text.chars().next()
}

pub fn last(text: &str) -> Option<char> {
    text.chars().next_back()
}

pub fn has_first(text: &str) -> bool {
    text.chars().next().is_some()
}

pub fn missing_last(text: &str) -> bool {
    text.chars().next_back().is_none()
}

pub fn first_or_question(text: &str) -> char {
    text.chars().next().unwrap_or('?')
}

pub fn require_first(text: &str) -> char {
    text.chars().next().unwrap()
}

pub fn last_code(text: &str) -> u32 {
    text.chars().next_back().unwrap_or('💡') as u32
}

pub fn classify_first(text: &str) -> u32 {
    match text.chars().next() {
        Some('a') => 1,
        Some('b') => 2,
        Some(ch) => ch as u32,
        None => 42,
    }
}

pub fn ends_with_marker(text: &str) -> bool {
    matches!(text.chars().next_back(), Some('!' | '?' | '💡'))
}

pub fn starts_with_digit(text: &str) -> bool {
    matches!(text.chars().next(), Some('0'..='9'))
}

pub fn first_is_astral(text: &str) -> bool {
    if let Some(ch) = text.chars().next() {
        ch >= '\u{10000}'
    } else {
        false
    }
}

pub fn last_or_blank(text: &str) -> char {
    if let Some(ch) = text.chars().next_back() {
        ch
    } else {
        ' '
    }
}

pub fn last_or_missing_is_x(text: &str) -> bool {
    text.chars().next_back().unwrap_or('x') == 'x'
}
