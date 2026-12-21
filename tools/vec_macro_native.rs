mod vec_macro;

fn main() {
    for a in [0, 1, 1234, u32::MAX] {
        for n in [0, 1, 3, 32] {
            println!(
                "[{a}, {n}, {:?}, {:?}, {:?}]",
                vec_macro::list(a, n),
                vec_macro::repeated(a, n),
                vec_macro::empty()
            );
        }
    }
}
