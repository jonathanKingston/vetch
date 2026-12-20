include!("../llbc_bounded_vec_traversal_fixture.rs");

fn main() {
    let titles = ["", "a\0b", "δίπλα", "🚲", "é", "e\u{301}", "\\\"\n"];
    for n in 0..=5 {
        for mask in 0..(1 << n) {
            for next_id in [0, 1, u32::MAX] {
                let input = Model {
                    next_id,
                    tasks: (0..n)
                        .map(|i| Task {
                            id: u32::MAX - i,
                            done: mask & (1 << i) != 0,
                            title: titles[((mask + i) as usize) % titles.len()].into(),
                        })
                        .collect(),
                };
                let output = snapshot(&input);
                let rows: Vec<_> = output
                    .tasks
                    .iter()
                    .map(|row| format!("[{},{},{:?}]", row.id, row.completed, row.title.as_bytes()))
                    .collect();
                println!(
                    "[{n},{mask},{next_id},{},{},[{}]]",
                    output.version,
                    output.next_id,
                    rows.join(",")
                );
            }
        }
    }
}
