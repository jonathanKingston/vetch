#[cfg(second_source)]
include!("../llbc_live_view_fixture.rs");
#[cfg(not(second_source))]
include!("../llbc_conditional_vector_traversal_fixture.rs");

fn main() {
    let titles = ["", "a\0b", "δίπλα", "🚲", "é", "e\u{301}", "\\\"\n"];
    for n in 0..=5 {
        for mask in 0..(1 << n) {
            for filter in [Filter::All, Filter::Active, Filter::Completed] {
                let input = Model {
                    next_id: u32::MAX,
                    filter,
                    tasks: (0..n)
                        .map(|i| Task {
                            id: u32::MAX - i,
                            done: mask & (1 << i) != 0,
                            title: titles[((mask + i) as usize) % titles.len()].into(),
                        })
                        .collect(),
                };
                let output = view(&input);
                let rows: Vec<_> = output
                    .rows
                    .iter()
                    .map(|row| format!("[{},{},{:?}]", row.id, row.done, row.title.as_bytes()))
                    .collect();
                println!(
                    "[{n},{mask},{},{},{},{},[{}]]",
                    filter as u32,
                    output.filter as u32,
                    output.active,
                    output.total,
                    rows.join(",")
                );
            }
        }
    }
}
