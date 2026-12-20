#[path = "llbc_promoted_str_fixture.rs"]
mod original;

fn main() {
    for flag in [false, true] {
        println!("[{flag},{}]", original::run(flag));
    }
}
