pub fn bytes_head(value: &[u8]) -> u32 {
    value[0] as u32
}

pub fn second(value: &[u8]) -> u32 {
    value[1] as u32
}

pub fn large(value: &[u8]) -> u32 {
    value[4294967294] as u32
}

pub fn at_max(value: &[u8]) -> u32 {
    value[4294967295] as u32
}

pub fn table_const() -> u32 {
    let xs = [3, 8, 13];
    xs[1]
}

pub fn table_arg(x: u32) -> u32 {
    let xs = [3, 8, x];
    xs[2]
}
