// Observe the unchanged inventory program compiled next to this file.
include!("source.rs");

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in [0, 1, u32::MAX - 1, u32::MAX] {
        match std::panic::catch_unwind(|| plus(n)) {
            Ok(y) => println!(r#"["plus",[{n}],{y}]"#),
            Err(_) => println!(r#"["plus",[{n}],"panic"]"#),
        }
        #[cfg(check)]
        println!(r#"["check",[{{"err":{n}}}],{}]"#, check(Err(n)));
        #[cfg(flag)]
        for k in [0, 1] {
            match std::panic::catch_unwind(|| flag(Ok(n), k)) {
                Ok(y) => println!(r#"["flag",[{{"ok":{n}}},{k}],{y}]"#),
                Err(_) => println!(r#"["flag",[{{"ok":{n}}},{k}],"panic"]"#),
            }
        }
    }
    #[cfg(check)]
    println!(r#"["check",[{{"ok":null}}],{}]"#, check(Ok(())));
    #[cfg(flag)]
    for b in [false, true] {
        for k in [1, u32::MAX] {
            println!(r#"["flag",[{{"err":{b}}},{k}],{}]"#, flag(Err(b), k));
        }
    }
    #[cfg(any(take, drop_item))]
    for mut v in [
        vec![],
        vec![0],
        vec![u32::MAX],
        vec![2, 0, 1],
        vec![0, u32::MAX],
        vec![7, 7],
    ] {
        #[cfg(take)]
        let (name, got) = ("take", std::panic::catch_unwind(|| take(v.clone())));
        #[cfg(drop_item)]
        let (name, got) = ("drop_item", {
            let mut borrowed = v.clone();
            let result =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop_item(&mut borrowed)));
            assert_eq!(borrowed, v.get(1..).unwrap_or(&[]));
            result
        });
        let args = format!("[{v:?}]");
        // Rust moves the owned vector. The existing JS interface exposes
        // the same splice effect as the borrowed case to retained aliases.
        if !v.is_empty() {
            v.remove(0);
        }
        let value = got
            .map(|x| x.to_string())
            .unwrap_or_else(|_| r#""panic""#.to_string());
        println!(r#"["{name}",{args},{value},{v:?}]"#);
    }
    #[cfg(toggle)]
    for tag in [0, u32::MAX] {
        for active in [false, true] {
            for b in [false, true] {
                let mut v = Sample { tag, active };
                let y = toggle(&mut v, b);
                println!(
                    r#"["toggle",[{{"tag":{tag},"active":{active}}},{b}],{y},{{"tag":{},"active":{}}}]"#,
                    v.tag, v.active
                );
            }
        }
    }
}
