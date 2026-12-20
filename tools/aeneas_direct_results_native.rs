mod aeneas_scalar_results_fixture;

fn main() {
    for b in [false, true] {
        for x in [0, 1, 7, u32::MAX] {
            match aeneas_scalar_results_fixture::pair(x, b) {
                Ok(n) => println!(r#"["pair",[{x},{b}],"ok",{n}]"#),
                Err(err) => println!(r#"["pair",[{x},{b}],"err",{err}]"#),
            }
        }
        match aeneas_scalar_results_fixture::fun(b) {
            Ok(()) => println!(r#"["fun",[{b}],"ok",null]"#),
            Err(n) => println!(r#"["fun",[{b}],"err",{n}]"#),
        }
    }
}
