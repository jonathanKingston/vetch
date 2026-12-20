// Compile next to an exact inventory source. The cfg selects its native
// observer only. The compiler receives the original file on its own.
include!("source.rs");

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, i32::MAX as u32, 1 << 31, u32::MAX - 1, u32::MAX] {
        match std::panic::catch_unwind(|| plus(n)) {
            Ok(y) => println!(r#"["plus",[{n}],"value",{y}]"#),
            Err(_) => println!(r#"["plus",[{n}],"panic",null]"#),
        }
        #[cfg(neg)]
        {
            let x = n as i32;
            println!(r#"["neg",[{x}],"value",{}]"#, neg(x));
        }
        #[cfg(any(shift, uns))]
        for count in [0, 1, 31, 32, 33, u32::MAX] {
            #[cfg(shift)]
            {
                let x = n as i32;
                match std::panic::catch_unwind(|| shift(x, count)) {
                    Ok(y) => println!(r#"["shift",[{x},{count}],"value",{y}]"#),
                    Err(_) => println!(r#"["shift",[{x},{count}],"panic",null]"#),
                }
            }
            #[cfg(uns)]
            println!(r#"["uns",[{n},{count}],"value",{}]"#, uns(n, count));
        }
    }
    #[cfg(fun)]
    for b in [false, true] {
        match fun(b) {
            Ok(()) => println!(r#"["fun",[{b}],"ok",null]"#),
            Err(e) => println!(r#"["fun",[{b}],"err",{e}]"#),
        }
    }
    #[cfg(source)]
    for (x, y) in [(0, 0), (1, u32::MAX), (u32::MAX, 1), (1 << 31, 9)] {
        println!(r#"["source",[{x},{y}],"vector",{:?}]"#, source(x, y));
    }
    #[cfg(is_empty)]
    for x in [
        "",
        " ",
        "\0",
        " a\n",
        "\u{3000}🐙\u{85}",
        "e\u{301}",
        "\u{feff} x",
        "中文\t",
    ] {
        println!(
            r#"["is_empty",[{:?}],"value",{}]"#,
            x.as_bytes(),
            is_empty(x)
        );
    }
}
