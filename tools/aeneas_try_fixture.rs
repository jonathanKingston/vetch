//! Rust's `?` operator on `Result<T, E>` with scalar payloads, for the generic checker.
//! Exports return scalars; the helpers that use `?` are inlined.

fn checked(x: u32) -> Result<u32, u8> {
    if x < 100 { Ok(x) } else { Err(7) }
}

fn sum(a: u32, b: u32) -> Result<u32, u8> {
    let x = checked(a)?;
    let y = checked(b)?;
    Ok(x + y)
}

fn first(a: u32) -> Result<bool, u8> {
    let x = checked(a)?;
    Ok(x == 0)
}

pub fn sum_or(a: u32, b: u32) -> u32 {
    match sum(a, b) {
        Ok(v) => v,
        Err(_) => 0,
    }
}

pub fn sum_code(a: u32, b: u32) -> u8 {
    match sum(a, b) {
        Ok(_) => 0,
        Err(c) => c,
    }
}

pub fn is_zero(a: u32) -> bool {
    match first(a) {
        Ok(z) => z,
        Err(_) => false,
    }
}
