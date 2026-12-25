//! Owned Vec<u32> literals. Repetition copies a word, not an arbitrary Clone
//! implementation. As elsewhere in this subset, allocation failure isn't modelled.

pub fn list(a: u32, b: u32) -> Vec<u32> {
    vec![a, b, a]
}

pub fn repeated(a: u32, n: u32) -> Vec<u32> {
    vec![a; n as usize]
}

pub fn empty() -> Vec<u32> {
    vec![]
}
