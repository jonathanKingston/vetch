#[allow(dead_code)]
mod result_try;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let inputs = [
        0,
        1,
        2,
        7,
        0x7fff_ffff,
        0x8000_0000,
        u32::MAX - 1000,
        u32::MAX - 999,
        u32::MAX - 1,
        u32::MAX,
    ];
    for a in inputs {
        for b in inputs {
            let (tag, n) = match result_try::checked_sub(a, b) {
                Ok(n) => ("ok", n),
                Err(n) => ("err", n),
            };
            let recovered = match std::panic::catch_unwind(|| result_try::recover(a, b)) {
                Ok(value) => value.to_string(),
                Err(payload) => {
                    assert_eq!(
                        payload.downcast_ref::<&str>(),
                        Some(&"attempt to add with overflow")
                    );
                    r#""panic""#.into()
                }
            };
            let (outer, inner, payload) = match result_try::nested(a, b) {
                Ok(Ok(n)) => ("ok", "ok", n.to_string()),
                Ok(Err(flag)) => ("ok", "err", flag.to_string()),
                Err(n) => ("err", "", n.to_string()),
            };
            let widened = match std::panic::catch_unwind(|| result_try::widen(a, b)) {
                Ok(Ok(value)) => format!(r#"{{"ok":{value}}}"#),
                Ok(Err(error)) => format!(r#"{{"err":{{"code":{}}}}}"#, error.code),
                Err(payload) => {
                    assert_eq!(
                        payload.downcast_ref::<&str>(),
                        Some(&"attempt to add with overflow")
                    );
                    r#""panic""#.into()
                }
            };
            println!(
                r#"[{a},{b},"{tag}",{n},{recovered},"{outer}","{inner}",{payload},{widened}]"#
            );
            for c in inputs {
                let (tag, value) = match std::panic::catch_unwind(|| result_try::chain(a, b, c)) {
                    Ok(Ok(n)) => ("ok", n),
                    Ok(Err(n)) => ("err", n),
                    Err(payload) => {
                        assert_eq!(
                            payload.downcast_ref::<&str>(),
                            Some(&"attempt to add with overflow")
                        );
                        ("panic", 0)
                    }
                };
                println!(r#"[{a},{b},{c},"{tag}",{value}]"#);
            }
        }
    }
}
