//! Observation adapter. All transitions run the unchanged public implementation.
#[allow(dead_code)]
#[path = "../src/todo.rs"]
mod todo;

fn hex(s: &str) -> String {
    s.as_bytes().iter().map(|b| format!("{b:02x}")).collect()
}
fn main() {
    let mut state = todo::new_model();
    let max = u32::MAX;
    let mut cases = vec![
        (0, 0, " \t\u{85}\u{200a} "),
        (0, 0, "  A🦀 \r"),
        (0, max, "\u{200a}é\0x\n\"\\\u{a0}"),
        (1, 2, ""),
        (1, 1, "ignored"),
        (3, 1, ""),
        (3, max, ""),
        (3, 2, ""),
        (1, 2, ""),
        (2, 3, ""),
        (max, 1, ""),
        (2, 1, ""),
        (1, 1, ""),
        (0, 0, "e\u{301}"),
        (3, 0, ""),
        (2, 3, ""),
        (2, 2, ""),
        (1, max, ""),
    ];
    let mode = std::env::args().nth(1);
    if matches!(mode.as_deref(), Some("updates" | "views" | "model")) {
        cases.extend([
            (0, 0, "left"),
            (0, 0, "middle"),
            (0, 0, "right"),
            (4, 5, "  中🦀 "),
            (4, max, "missing"),
            (4, 6, "\u{feff}"),
            (5, 1, ""),
            (5, 1, ""),
            (5, 0, ""),
            (1, 4, ""),
            (1, 5, ""),
            (6, 0, ""),
            (6, 0, ""),
            (4, 6, "\u{2003}"),
            (4, 6, ""),
            (0, 0, "last"),
            (5, 1, ""),
            (6, 0, ""),
        ]);
    }
    for (code, arg, text) in cases {
        let changed = match code {
            4 => todo::edit(&mut state, arg, text),
            5 => todo::set_all(&mut state, arg == 1),
            6 => todo::clear_completed(&mut state),
            _ => todo::dispatch(&mut state, code, arg, text),
        };
        let rows = state
            .tasks
            .iter()
            .map(|t| format!("[{},{},\"{}\"]", t.id, t.done, hex(&t.title)))
            .collect::<Vec<_>>()
            .join(",");
        let observations = if matches!(mode.as_deref(), Some("views" | "model")) {
            let view = todo::view(&state);
            let saved = todo::snapshot(&state);
            let restored = if mode.as_deref() == Some("model") {
                let m = todo::restore(&saved);
                let tasks = m
                    .tasks
                    .iter()
                    .map(|t| format!("[{},{},\"{}\"]", t.id, t.done, hex(&t.title)))
                    .collect::<Vec<_>>()
                    .join(",");
                format!(",[{},{},[{tasks}]]", m.next_id, m.filter as u32)
            } else {
                String::new()
            };
            let selected = view
                .rows
                .iter()
                .map(|t| format!("[{},{},\"{}\"]", t.id, t.done, hex(&t.title)))
                .collect::<Vec<_>>()
                .join(",");
            let stored = saved
                .tasks
                .iter()
                .map(|t| format!("[{},{},\"{}\"]", t.id, t.completed, hex(&t.title)))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                ",[{},{},{},[{}]],[{},{},[{}]]{restored}",
                view.active,
                view.total,
                view.filter as u32,
                selected,
                saved.version,
                saved.next_id,
                stored
            )
        } else {
            String::new()
        };
        println!(
            "[{code},{arg},\"{}\",{changed},{},{},[{rows}]{observations}]",
            hex(text),
            state.next_id,
            state.filter as u32
        );
    }
}
