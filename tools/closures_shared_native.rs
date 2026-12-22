//! Native inputs for both closure certificate groups and capture ordering.
mod aeneas_closure_fixture;
mod closure_copies;
#[allow(dead_code)]
mod closures;

fn observe<T: std::fmt::Debug, U: std::fmt::Display>(
    module: &str,
    name: &str,
    args: &[T],
    evaluate: impl FnOnce() -> U + std::panic::UnwindSafe,
) {
    let result =
        std::panic::catch_unwind(evaluate).map_or_else(|_| "panic".to_owned(), |n| n.to_string());
    println!("{module}\t{name}\t{args:?}\t{result}");
}

fn main() {
    use aeneas_closure_fixture as fixture;
    std::panic::set_hook(Box::new(|_| {}));
    let values = [
        0,
        1,
        2,
        3,
        4,
        7,
        31,
        255,
        256,
        65534,
        65535,
        65536,
        1 << 30,
        1 << 31,
        u32::MAX - 1,
        u32::MAX,
    ];
    for x in values {
        observe("closures", "direct", &[x], || closures::direct(x));
        observe("closures", "chained", &[x], || closures::chained(x));
        observe("closures", "flag", &[x], || closures::flag(x));
        observe("aeneas_closure_fixture", "direct", &[x], || {
            fixture::direct(x)
        });
        for k in values {
            let pairs = [
                (
                    "closures",
                    "captured",
                    closures::captured as fn(u32, u32) -> u32,
                ),
                ("aeneas_closure_fixture", "captured", fixture::captured),
                ("closures", "generic", closures::generic),
                ("closures", "mapped", closures::mapped),
                ("closures", "chained_closure", closures::chained_closure),
                ("closures", "filtered", closures::filtered),
                ("closures", "bumped", closures::bumped),
                ("closures", "selected_bump", closures::selected_bump),
                ("aeneas_closure_fixture", "chained", fixture::chained),
                ("aeneas_closure_fixture", "picked", fixture::picked),
                ("closure_copies", "snapshot", closure_copies::snapshot),
                ("closure_copies", "copied", closure_copies::copied),
                ("closure_copies", "eager", closure_copies::eager),
                ("closure_copies", "lazy", closure_copies::lazy),
                (
                    "closure_copies",
                    "borrowed_state",
                    closure_copies::borrowed_state,
                ),
                ("closure_copies", "moved_state", closure_copies::moved_state),
                ("closure_copies", "repeated", closure_copies::repeated),
                ("closure_copies", "empty_pack", closure_copies::empty_pack),
                ("closure_copies", "pair_pack", closure_copies::pair_pack),
                (
                    "closure_copies",
                    "private_call",
                    closure_copies::private_call,
                ),
            ];
            for (module, name, f) in pairs {
                observe(module, name, &[x, k], || f(x, k));
            }
        }
    }
    // Keep loop lengths bounded while exercising overflow and remainder by zero.
    for n in [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 31, 32, 127, 255, 256] {
        for k in values {
            observe("closures", "running", &[n, k], || closures::running(n, k));
            observe("closures", "tally", &[n, k], || closures::tally(n, k));
            observe("closures", "tally_fields", &[n, k], || {
                closures::tally_fields(n, k)
            });
        }
    }
    let signed = [
        i32::MIN,
        i32::MIN + 1,
        -9,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        4,
        7,
        31,
        65535,
        i32::MAX - 1,
        i32::MAX,
    ];
    for a in signed {
        for b in signed {
            observe("closures", "once", &[a, b], || closures::once(a, b));
            observe("closures", "tests", &[a, b], || closures::tests(a, b));
            observe("closures", "fallback", &[a, b], || closures::fallback(a, b));
        }
    }
}
