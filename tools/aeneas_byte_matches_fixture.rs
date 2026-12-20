//! Prepared source fixtures, not yet freshly extracted/accepted or scanner support.
pub fn boundary(value: u8) -> u32 {
    match value {
        0 => 7,
        255 => 11,
        _ => 13,
    }
}
pub fn grouped(value: u8) -> u8 {
    match value {
        0 | 1 | 255 => value,
        _ => 7,
    }
}
pub fn local(raw: u32) -> u32 {
    let byte = raw as u8;
    let result = match byte {
        0 => 1,
        255 => 2,
        _ => 3,
    };
    result + 1
}
pub fn returning(value: u8) -> u8 {
    match value {
        0 => return 255,
        255 => return 0,
        _ => {}
    }
    value
}
pub fn looping(value: u8, steps: u32) -> u32 {
    let mut count = 0;
    let mut index = 0;
    while index < steps {
        match value {
            0 => count += 1,
            255 => count += 2,
            _ => count += 3,
        }
        index += 1;
    }
    count
}
// Existing refusals must remain; these do not become byte arithmetic/pointer support.
// (`unsupported_add` keeps its name from before checked u8 arithmetic was certified; it
// now exercises a u8 shift, which the exporter still refuses.)
pub fn unsupported_add(a: u8, b: u8) -> u8 {
    a << b
}
pub fn unsupported_usize(value: usize) -> usize {
    value
}
