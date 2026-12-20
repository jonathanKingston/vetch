mod text_maps;
use text_maps::{definition_slot, definitions, replace};

fn main() {
    let mut maps = [definitions(), definitions()];
    for (slot, name, commit) in [
        (0, "", false),
        (0, "__proto__", true),
        (0, "__proto__", false),
        (1, "__proto__", true),
        (0, "constructor", false),
        (0, "constructor", true),
        (0, "toString", true),
        (0, "🙂", true),
        (0, "é", true),
        (0, "e\u{301}", true),
        (0, "é", true),
        (1, "", false),
        (1, "🙂", true),
        (1, "", true),
    ] {
        println!("{}", definition_slot(&mut maps[slot], name, commit));
    }
    for value in [0, u32::MAX, 1] {
        let old = replace(&mut maps[0], "missing", value);
        println!(
            "{}",
            old.map_or("null".to_owned(), |value| value.to_string())
        );
    }
    println!("{}", definition_slot(&mut maps[0], "unseen", false));
    println!("{}", definition_slot(&mut maps[1], "missing", false));
}
