// Emit one JSON [export, arguments, outcome] row per real Rust call.
// The inputs contain only integers, bools and byte lists, including UTF-8 text.
use byte_vectors as bytes;
use certify_crate_fixture as fixture;
use std::fmt::Debug;
use std::panic::{self, UnwindSafe};

fn check<T: Debug>(name: &str, args: String, run: impl FnOnce() -> T + UnwindSafe) {
    match panic::catch_unwind(run) {
        Ok(value) => println!(r#"["{name}",[{args}],{value:?}]"#),
        Err(_) => println!(r#"["{name}",[{args}],"panic"]"#),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let words = [
        0,
        1,
        2,
        3,
        7,
        9,
        10,
        11,
        255,
        256,
        65535,
        65536,
        65537,
        1 << 30,
        i32::MAX as u32,
        1 << 31,
        u32::MAX - 1,
        u32::MAX,
    ];
    let counts = [0, 1, 2, 3, 4, 5, 7, 11, 15, 31, 32, 33, 127, 255, 256, 257];
    for a in words {
        for n in counts {
            check("play", format!("{n},{a}"), || quickstart::play(n, a));
        }
        for b in words {
            check("area", format!("{a},{b}"), || fixture::area(a, b));
            for max in words {
                check("clampAdd", format!("{a},{b},{max}"), || {
                    quickstart::clamp_add(a, b, max)
                });
            }
            for n in counts {
                check("rotate", format!("{n},{a},{b}"), || {
                    fixture::rotate(n, a, b)
                });
            }
        }
    }
    for n in counts {
        for flag in [false, true] {
            check("flip", format!("{n},{flag}"), || fixture::flip(n, flag));
        }
    }

    for n in (0u32..32).chain([64, 127, 128, 255, 256, 257, 1024]) {
        let data: Vec<_> = (0..n).map(|i| (i * 37 + 19) as u8).collect();
        check("copy_bytes", format!("{data:?}"), || {
            bytes::copy_bytes(&data)
        });
        for index in [0, 1, n / 2, n.saturating_sub(1), n, n + 1, u32::MAX] {
            check("at", format!("{data:?},{index}"), || {
                bytes::at(&data, index)
            });
        }
        // last takes &mut Vec, so the remaining elements are observable too.
        let mut remaining = data.clone();
        let value = bytes::last(&mut remaining);
        println!(r#"["last",[{data:?}],[{value},{remaining:?}]]"#);
    }
    for text in ["", "a\0b", "x\ny", "\u{feff}hello", "e\u{301}", "é日😀"] {
        let raw = text.as_bytes();
        check("utf8_bytes", format!("{raw:?}"), || bytes::utf8_bytes(text));
        for i in (0..=raw.len() as u32).chain([u32::MAX]) {
            check("utf8_byte", format!("{raw:?},{i}"), || {
                bytes::utf8_byte(text, i)
            });
        }
    }
}
