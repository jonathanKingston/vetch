mod explicit;

fn main() {
    for phase in u8::MIN..=u8::MAX {
        let row = (u8::MIN..=u8::MAX)
            .map(|event| explicit::step(phase, event).to_string())
            .collect::<Vec<_>>()
            .join(",");
        println!("{row}");
    }
}
