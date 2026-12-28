// Closures in the default emitter: non-capturing and capturing closures
// called directly or through a generic `F: Fn*` parameter, and the closure
// combinators on `Option` (`map`, `and_then`, `filter`, `is_some_and`,
// `is_none_or`, `map_or`, `unwrap_or_else`, `or_else`).

struct Tally {
    count: u32,
    sum: u32,
}

fn apply<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(x)
}

fn twice<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(f(x))
}

fn each<F: FnMut(u32)>(mut f: F, n: u32) {
    for i in 0..n {
        f(i);
    }
}

fn consume<F: FnOnce() -> i32>(f: F) -> i32 {
    f()
}

fn half(x: u32) -> Option<u32> {
    if x % 2 == 0 { Some(x / 2) } else { None }
}

fn positive(x: i32) -> Option<i32> {
    if x > 0 { Some(x) } else { None }
}

pub fn direct(x: u32) -> u32 {
    let add_one = |v: u32| v + 1;
    let square = |v: u32| v * v;
    square(add_one(x))
}

pub fn captured(x: u32, k: u32) -> u32 {
    let scale = |v: u32| v * k;
    let offset = move |v: u32| v + k;
    offset(scale(x))
}

pub fn generic(x: u32, k: u32) -> u32 {
    apply(|v| v + k, x) + twice(|v| v * 2, x)
}

pub fn tally(n: u32, k: u32) -> u32 {
    let mut state = Tally { count: 0, sum: 0 };
    // `move` captures the `&mut Tally` itself; `tally_fields` below captures
    // `&mut state.count` and `&mut state.sum` instead.
    let tally = &mut state;
    each(
        move |i| {
            if i % k == 0 {
                tally.count += 1;
                tally.sum += i;
            }
        },
        n,
    );
    state.count * 1000 + state.sum
}

pub fn once(a: i32, b: i32) -> i32 {
    consume(move || a - b)
}

pub fn mapped(x: u32, k: u32) -> u32 {
    match half(x).map(|v| v + k) {
        Some(v) => v,
        None => 0,
    }
}

pub fn chained(x: u32) -> u32 {
    half(x).and_then(|v| half(v)).map_or(7, |v| v * 3)
}

pub fn chained_closure(x: u32, limit: u32) -> u32 {
    half(x)
        .and_then(|v| if v < limit { Some(v + 1) } else { None })
        .unwrap_or_else(|| limit * 2)
}

pub fn filtered(x: u32, k: u32) -> u32 {
    half(x).filter(|v| *v > k).unwrap_or(1)
}

pub fn tests(x: i32, k: i32) -> u32 {
    let some = if positive(x).is_some_and(|v| v > k) {
        2
    } else {
        0
    };
    let none_or = if positive(x).is_none_or(|v| v % 2 == 0) {
        1
    } else {
        0
    };
    some + none_or
}

pub fn fallback(x: i32, k: i32) -> i32 {
    positive(x).or_else(|| positive(k)).unwrap_or(-1)
}

pub fn flag(x: u32) -> bool {
    match half(x).map(|v| v > 10) {
        Some(big) => big,
        None => false,
    }
}

// A shared reborrow must observe the preceding write through a mutable loan.
fn read(target: &u32) -> u32 {
    *target
}

fn bump_read(target: &mut u32, by: u32) -> u32 {
    *target += by;
    // A shared reborrow passes the updated number to the callee.
    read(target)
}

pub fn selected_bump(x: u32, by: u32) -> u32 {
    let mut value = x;
    let mut other = bump_read(&mut value, by);
    // The false arm moves an unnamed &mut temporary. Read the selected
    // local directly so a write to the wrong cell is observable.
    let alias = if x > 5 { &mut value } else { &mut other };
    bump_read(alias, 1);
    *alias += by;
    if x > 5 { value } else { other }
}

fn bump(target: &mut u32, by: u32) {
    *target += by;
}

pub fn bumped(x: u32, by: u32) -> u32 {
    let mut value = x;
    bump(&mut value, by);
    let alias = &mut value;
    bump(alias, 1);
    *alias += by;
    value
}

pub fn running(n: u32, k: u32) -> u32 {
    let mut total = 0;
    let mut odd = false;
    each(
        |i| {
            total += i * k;
            odd = !odd;
        },
        n,
    );
    if odd { total } else { total + 1 }
}

pub fn tally_fields(n: u32, k: u32) -> u32 {
    let mut state = Tally { count: 0, sum: 0 };
    each(
        |i| {
            if i % k == 0 {
                state.count += 1;
                state.sum += i;
            }
        },
        n,
    );
    state.count * 1000 + state.sum
}
