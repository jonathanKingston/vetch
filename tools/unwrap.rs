// `unwrap`, `expect` and `unwrap_or` on Option and Result in the default emitter.

fn half(value: u32) -> Option<u32> {
    if value % 2 == 0 { Some(value / 2) } else { None }
}

fn parse(value: u32) -> Result<u32, u32> {
    if value == 0 { Err(1) } else { Ok(value) }
}

fn check(value: i32) -> Result<(), bool> {
    if value < 0 { Err(true) } else { Ok(()) }
}

pub fn half_unwrap(value: u32) -> u32 {
    half(value).unwrap()
}

pub fn half_expect(value: u32) -> u32 {
    half(value).expect("an even number")
}

pub fn half_or(value: u32, fallback: u32) -> u32 {
    half(value).unwrap_or(fallback)
}

pub fn checked(left: i32, right: i32) -> i32 {
    left.checked_mul(right).unwrap_or(-1)
}

pub fn parse_unwrap(value: u32) -> u32 {
    parse(value).unwrap()
}

pub fn parse_expect(value: u32) -> u32 {
    parse(value).expect("a nonzero number") + 1
}

pub fn parse_or(value: u32) -> u32 {
    parse(value).unwrap_or(7)
}

pub fn check_unwrap(value: i32) -> i32 {
    check(value).unwrap();
    value
}
