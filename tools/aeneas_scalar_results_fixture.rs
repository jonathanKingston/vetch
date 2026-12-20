// Two direct scalar Result producers from the retained public API probes.
pub fn pair(x: u32, b: bool) -> Result<u32, bool> {
    if b { Ok(x) } else { Err(b) }
}

pub fn fun(x: bool) -> Result<(), u32> {
    if x { Ok(()) } else { Err(3) }
}
