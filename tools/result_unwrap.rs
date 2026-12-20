// Result methods other than `?`, `unwrap`, `expect` and `unwrap_or` are not lowered yet.

fn parse(value: u32) -> Result<u32, u32> {
    if value == 0 { Err(1) } else { Ok(value) }
}

pub fn force(value: u32) -> u32 {
    parse(value).unwrap_err()
}
