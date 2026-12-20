// Closure shapes certified against the default emitter's JavaScript by the
// generic Lean checker (tools/certify_aeneas_units.py).
pub fn direct(x: u32) -> u32 {
    let add_one = |v: u32| v + 1;
    add_one(x)
}
pub fn captured(x: u32, k: u32) -> u32 {
    let shift = |v: u32| v + k;
    shift(x)
}
pub fn chained(x: u32, k: u32) -> u32 {
    let up = |v: u32| v + k;
    let down = |v: u32| v - 1;
    down(up(x))
}
pub fn picked(x: u32, k: u32) -> u32 {
    let pick = |v: u32| if v < k { v } else { k };
    pick(x)
}
