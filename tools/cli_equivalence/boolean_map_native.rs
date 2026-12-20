include!("../llbc_set_all_source_fixture.rs");

fn main() {
    for n in 0..=5 {
        for initial in 0..(1u32 << n) {
            for requested in [false, true] {
                let mut value = Collection {
                    entries: (0..n)
                        .map(|i| Entry {
                            key: u32::MAX - i,
                            selected: initial & (1 << i) != 0,
                        })
                        .collect(),
                };
                for next in [requested, requested, !requested] {
                    let changed = set_all(&mut value, next);
                    let mask = value.entries.iter().enumerate().fold(0, |state, (i, row)| {
                        assert_eq!(row.key, u32::MAX - i as u32);
                        state | (u32::from(row.selected) << i)
                    });
                    println!("[{n},{initial},{next},{changed},{mask}]");
                }
            }
        }
    }
}
