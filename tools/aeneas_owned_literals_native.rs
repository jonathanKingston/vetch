#[path = "llbc_owned_text_fixture.rs"]
mod original;

fn main() {
    for value in [original::make(), original::into_record().title] {
        for byte in value.as_bytes() {
            print!("{byte:02x}");
        }
        println!();
    }
}
