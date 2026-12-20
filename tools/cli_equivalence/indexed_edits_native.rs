include!("../llbc_indexed_removal_source_fixture.rs");

fn main() {
    let ids = [0, 1, 1, u32::MAX];
    for len in 0..=ids.len() {
        for mask in 0..1u32 << len {
            for op in ["remove", "toggle", "clear_completed"] {
                for id in [0, 1, 2, u32::MAX] {
                    let mut model = Model {
                        tasks: (0..len)
                            .map(|i| Task {
                                id: ids[i],
                                done: mask & (1 << i) != 0,
                                title: i.to_string(),
                            })
                            .collect(),
                    };
                    let changed = match op {
                        "remove" => remove(&mut model, id),
                        "toggle" => toggle(&mut model, id),
                        _ => clear_completed(&mut model),
                    };
                    let order: Vec<_> = model
                        .tasks
                        .iter()
                        .map(|t| t.title.parse::<usize>().unwrap())
                        .collect();
                    let after: Vec<_> = model.tasks.iter().map(|t| t.done).collect();
                    println!(r#"["{op}",{len},{mask},{id},{changed},{order:?},{after:?}]"#);
                    if op == "clear_completed" {
                        break;
                    }
                }
            }
        }
    }
}
