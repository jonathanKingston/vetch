//! Rust `Result<T, E>` with scalar payloads, for the generic checker.
//! Exports return scalars; the helpers that build results are inlined.

fn checked(x: u32) -> Result<u32, u8> {
    if x < 100 { Ok(x) } else { Err(7) }
}

fn flag(b: bool) -> Result<bool, bool> {
    if b { Ok(true) } else { Err(false) }
}

pub fn or_zero(x: u32) -> u32 {
    match checked(x) {
        Ok(v) => v,
        Err(_) => 0,
    }
}

pub fn code(x: u32) -> u8 {
    match checked(x) {
        Ok(_) => 0,
        Err(c) => c,
    }
}

pub fn either(b: bool) -> bool {
    match flag(b) {
        Ok(v) => v,
        Err(e) => !e,
    }
}
