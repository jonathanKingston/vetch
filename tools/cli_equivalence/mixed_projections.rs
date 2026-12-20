// Exercise existing bodies together, in a different declaration order
// from the certificate and the public filter.
include!("mixed_reads.rs");
include!("nested_vectors/values.rs");
include!("record_vectors/values.rs");

#[cfg(projection_oracle)]
fn main() {
    for n in [0, 1, 2, 17, 1 << 31, u32::MAX - 1] {
        for b in [true, false] {
            let items = || vec![Sample { tag: n, active: !b }, Sample { tag: 0, active: b }];
            let rows = || vec![vec![n], vec![0, 1, n + 1]];
            println!(
                "[{n},{b},{},{},{},{},{},{}]",
                tags(items()),
                inner(rows()),
                plus(n),
                active(items()),
                nested(rows()),
                flag(vec![vec![!b, b]])
            );
        }
    }
}
