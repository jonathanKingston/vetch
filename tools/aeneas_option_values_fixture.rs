// Keep the existing text workload intact and test both branch polarities.
include!("cli_equivalence/optional_text.rs");

pub fn to_i(n: i32, b: bool) -> Option<i32> {
    if b { Some(n) } else { None }
}

pub fn always(n: i32) -> Option<i32> {
    Some(n)
}

#[cfg(signed_oracle)]
fn main() {
    for x in [i32::MIN, -1, 0, 1, i32::MAX] {
        for b in [false, true] {
            let expected = to_i(x, b).map_or_else(|| "null".into(), |v| v.to_string());
            println!("[{x},{b},{expected},{}]", always(x).unwrap());
        }
    }
}
