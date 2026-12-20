mod integer_to_string;

fn main() {
    for n in [
        i32::MIN,
        i32::MIN + 1,
        -100,
        -10,
        -1,
        0,
        1,
        9,
        10,
        100,
        i32::MAX,
    ] {
        println!(
            "signed_decimal {n} {}",
            integer_to_string::signed_decimal(n)
        );
    }
    for n in [0, 1, 9, 10, 99, 100, 1 << 31, u32::MAX - 1, u32::MAX] {
        println!(
            "unsigned_decimal {n} {}",
            integer_to_string::unsigned_decimal(n)
        );
    }
}
