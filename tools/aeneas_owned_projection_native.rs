#![allow(dead_code)]
include!("llbc_app_drop_witness_fixture.rs");

fn main() {
    for next_id in [0, 1, u32::MAX] {
        for active in [false, true] {
            for editing in [None, Some(u32::MAX)] {
                let model = Model {
                    tasks: vec![Task {
                        id: 1,
                        title: "🦀\0β".to_owned(),
                    }],
                    next_id,
                    filter: if active { Filter::Active } else { Filter::All },
                };
                let app = App {
                    model,
                    editing,
                    listeners: vec![Listener { raw: u32::MAX }],
                };
                println!("{}", consume(app));
            }
        }
    }
    println!("---");
    for id in [0, 1, u32::MAX] {
        for title in ["", "Grüße", "📚", "a\0b"] {
            retain_task_drop(Task {
                id,
                title: title.to_owned(),
            });
            println!("ok");
        }
    }
}
