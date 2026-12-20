// Independent outcomes from the original fixture, including the add
// whose result is unused for two of the three recognised codes.
mod numeric_enum;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for flag in [false, true] {
        let n = numeric_enum::register(flag);
        println!(r#"["register",[{flag}],{n}]"#);
    }
    for code in [0, 1, 2, 3, 7, 8, 9, u32::MAX - 1, u32::MAX] {
        let n = numeric_enum::respond(code);
        let remapped = numeric_enum::respond_remapped(code);
        println!(r#"["respond",[{code}],{n}]"#);
        println!(r#"["respond_remapped",[{code}],{remapped}]"#);
        for amount in [0, 1, u32::MAX - 1, u32::MAX] {
            let result = std::panic::catch_unwind(|| numeric_enum::respond_checked(code, amount));
            let n = match result {
                Ok(value) => value.to_string(),
                Err(_) if matches!(code, 2 | 8 | u32::MAX) && amount == u32::MAX => {
                    String::from(r#""panic""#)
                }
                Err(error) => std::panic::resume_unwind(error),
            };
            println!(r#"["respond_checked",[{code},{amount}],{n}]"#);
        }
    }
}
