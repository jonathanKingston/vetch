//! Observation adapter for the actual standalone storage functions.
#[path = "todo_json_fixture.rs"]
mod fixture;
use fixture::{decode, encode, todo};

fn hex(s: &str) -> String {
    s.as_bytes().iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let controls = (0..32).map(char::from).collect::<String>();
    for title in ["", "\"\\", "a\n🦀", "e\u{301}", "\u{feff}文", &controls] {
        let saved = todo::Snapshot {
            version: 1,
            next_id: u32::MAX,
            tasks: vec![
                todo::SavedTask {
                    id: 1,
                    completed: false,
                    title: title.into(),
                },
                todo::SavedTask {
                    id: u32::MAX - 1,
                    completed: true,
                    title: "end".into(),
                },
            ],
        };
        let text = encode(&saved);
        let first = decode(&text).expect("canonical form");
        assert_eq!(encode(&first), text);
        println!("[\"{}\",\"{}\",true]", hex(title), hex(&text));
        for candidate in [
            text.replacen("4294967295", "4294967296", 1),
            text.replacen("false", "0", 1),
            text.replacen("1,", "01,", 1),
            text.replacen("]}", ",]}", 1),
            format!("{text} "),
            text[..text.len() - 1].into(),
        ] {
            assert!(decode(&candidate).is_none());
            println!("[\"\",\"{}\",false]", hex(&candidate));
        }
    }
}
