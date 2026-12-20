include!("example.rs");

fn main() {
    for (x, y) in [(0, u32::MAX), (17, 9), (u32::MAX, 0), (1, 1)] {
        let mut v = vec![x, y];
        let mut bits = vec![x < y];
        put(&mut bits, y < x);
        let first = drop_item(&mut v);
        println!(
            "[{},{},{},{},{v:?},{:?},{bits:?},{},{},{},{:?}]",
            lookup(vec![x, y], 1),
            at(&vec![x, y], 0),
            shared(&vec![y]),
            first,
            transfer(vec![y, x]),
            bit(bits.clone()),
            nested(vec![vec![y, x]]),
            take(vec![x, y]),
            source(x, y)
        );
    }
}
