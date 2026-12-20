#[cfg(not(unsigned_result))]
#[path = "select_signed.rs"]
mod original;
#[cfg(not(unsigned_result))]
use original::select_signed as classify;

#[cfg(unsigned_result)]
#[allow(dead_code)]
#[path = "signed_float.rs"]
mod original;
#[cfg(unsigned_result)]
use original::sign as classify;

fn main() {
    for input in [
        i32::MIN,
        i32::MIN + 1,
        -2,
        -1,
        0,
        1,
        2,
        i32::MAX - 1,
        i32::MAX,
    ] {
        println!("[{input},{}]", classify(input));
    }
}
