// 16th-note clock, base and swing in integer microseconds.
// Invalid bounds return zero. Phase 0 is the first (long) half of the pair.
#[no_mangle]
pub extern "C" fn step_micros(base:u32, delta:u32, phase:u32)->u32 {
    if base < 50_000 { return 0; }
    if base > 375_000 { return 0; }
    if delta > 187_500 { return 0; }
    if delta > base { return 0; }
    if delta == base { return 0; }
    if phase == 0 { return base + delta; }
    if phase == 1 { return base - delta; }
    0
}
pub fn stream(_unused:&[u8],base:u32,delta:u32,phase:u32)->u32 {step_micros(base,delta,phase)}
