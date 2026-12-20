mod try_from_enum;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for code in [
        0,
        1,
        7,
        8,
        9,
        98,
        99,
        100,
        2147483648,
        u32::MAX - 1,
        u32::MAX,
    ] {
        let observed = try_from_enum::classify(code);
        println!(r#"["classify",{code},{observed}]"#);
        match std::panic::catch_unwind(|| try_from_enum::remapped(code)) {
            Ok(n) => println!(r#"["remapped",{code},{n}]"#),
            Err(panic) => {
                assert_eq!(code, 99);
                assert_eq!(panic.downcast_ref::<&str>(), Some(&"special rejection"));
                println!(r#"["remapped",{code},"panic"]"#);
            }
        }
    }
}
