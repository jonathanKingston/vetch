fn maybe(selected: bool, n: u32) -> Option<u32> {
    if selected { Some(n) } else { None }
}

pub fn present(selected: bool, n: u32) -> bool {
    maybe(selected, n).is_some()
}

pub fn absent(selected: bool, n: u32) -> bool {
    maybe(selected, n).is_none()
}

// Use both the original and its Copy, with different fallbacks and a checked
// addition on just the copy's path.
pub fn copied(selected: bool, n: u32, use_copy: bool) -> u32 {
    let source = maybe(selected, n);
    let saved = source;
    if use_copy {
        match saved {
            Some(v) => v + 1,
            None => 17,
        }
    } else {
        match source {
            Some(v) => v,
            None => 23,
        }
    }
}
