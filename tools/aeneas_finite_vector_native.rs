#[path = "llbc_private_vector_observation_fixture.rs"]
mod source;

fn main() {
    for flag in [false, true] {
        println!("{}", source::observe(flag));
    }
}
