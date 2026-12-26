// Scalar capture cases where aliasing a caller's local would change the answer.
pub fn snapshot(mut x: u32, k: u32) -> u32 {
    let before = move |v: u32| v + x;
    x = k;
    before(x)
}

pub fn copied(x: u32, k: u32) -> u32 {
    let add = |n: u32| n + x;
    let copy = add;
    copy(k) + add(k)
}

fn adjust(n: u32) -> u32 {
    if n > 3 { n - 1 } else { n + 2 }
}

pub fn private_call(x: u32, k: u32) -> u32 {
    let choose = |a: u32, b: u32| adjust(if a < x { a } else { b });
    choose(k, x)
}

fn nonzero(x: u32) -> Option<u32> {
    if x == 0 { None } else { Some(x) }
}

// The same overflow is eager on map_or and lazy on unwrap_or_else.
pub fn eager(x: u32, k: u32) -> u32 {
    nonzero(x).map_or(k + 1, |v| v)
}

pub fn lazy(x: u32, k: u32) -> u32 {
    nonzero(x).unwrap_or_else(|| k + 1)
}

// Each invocation updates the same captured place. The final read
// distinguishes a loan of the original from a moved copy.
pub fn borrowed_state(mut x: u32, k: u32) -> u32 {
    let mut step = |v: u32| {
        x += v;
        x
    };
    step(k) + step(1) + x
}

struct Counter {
    n: u32,
}

pub fn moved_state(x: u32, k: u32) -> u32 {
    let mut state = Counter { n: x };
    let mut step = move |v: u32| {
        state.n += v;
        state.n
    };
    step(k) + step(1) + state.n
}

fn twice_mut<F: FnMut(u32)>(mut f: F) {
    f(0);
    f(1);
}

pub fn repeated(mut x: u32, k: u32) -> u32 {
    twice_mut(|i| x += i + k);
    x
}

// The argument pack and the return value both have type (). Only the
// argument pack is part of the closure calling convention.
pub fn empty_pack(mut x: u32, k: u32) -> u32 {
    let mut add = || x += k;
    add();
    add();
    x
}

pub fn pair_pack(mut x: u32, k: u32) -> u32 {
    let mut step = |a: u32, b: u32| {
        x += a;
        x -= b;
        x
    };
    step(k, 1) + step(2, k) + x
}
