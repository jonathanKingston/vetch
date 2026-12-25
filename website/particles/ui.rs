#![no_std]
const N: usize = 4096;
const W: i32 = 1000;
const H: i32 = 563;
const PX: i32 = 256;
static mut POINTS: [i32; N * 4] = [0; N * 4];
static mut DRAW: [f32; N * 2] = [0.0; N * 2];
static mut X: i32 = 500 * PX;
static mut Y: i32 = 281 * PX;
static mut TWIST: i32 = 19;
static mut ENGINE: i32 = 0;
static mut RUNNING: i32 = 0;
static mut LAST: f64 = 0.0;

#[link(wasm_import_module = "env")]

extern "C" {
    fn canvas(w: i32, h: i32, caption: *const u8, length: usize);
    fn control(kind: i32, id: i32, label: *const u8, len: usize, low: i32, high: i32, initial: i32);
    fn option(id: i32, value: i32, label: *const u8, len: usize);
    fn status(running: i32, engine: i32, count: i32);
    fn step(engine: i32, n: i32, x: i32, y: i32, twist: i32);
    fn fill(color: i32);
    fn rect(x: f64, y: f64, width: f64, height: f64);
    fn marks(xy: *const f32, count: usize, size: f64);
}

#[no_mangle]
pub extern "C" fn positions() -> *mut i32 { core::ptr::addr_of_mut!(POINTS).cast() }

#[no_mangle]
pub extern "C" fn setup(reduced_motion: i32, initial_engine: i32) {
    unsafe {
        RUNNING = (reduced_motion == 0) as i32;
        ENGINE = initial_engine.clamp(0, 4);
        let label = b"Particle trajectories";
        canvas(W, H, label.as_ptr(), label.len());
        let label = b"Engine";
        control(0, 0, label.as_ptr(), label.len(), 0, 0, 0);
        for (value, label) in [(0, "Direct Wasm"), (1, "Handwritten JS reference"), (2, "Emitted JS"), (3, "Bytecode + JS VM"), (4, "Bytecode + Wasm VM")] {
            option(0, value, label.as_ptr(), label.len());
        }
        let label = b"Twist";
        control(1, 1, label.as_ptr(), label.len(), -32, 32, TWIST);
        let label = b"Pause";
        control(2, 2, label.as_ptr(), label.len(), 0, 0, 0);
        let label = b"Reset";
        control(2, 3, label.as_ptr(), label.len(), 0, 0, 0);
        status(RUNNING, ENGINE, N as i32);
    }
}

#[no_mangle]
pub extern "C" fn input(id: i32, value: i32) {
    unsafe {
        match id {
            0 => ENGINE = value.clamp(0, 4),
            1 => TWIST = value.clamp(-32, 32),
            2 => RUNNING ^= 1,
            _ => return,
        }
        status(RUNNING, ENGINE, N as i32);
    }
}

#[no_mangle]
pub extern "C" fn pointer(x: f64, y: f64) {
    unsafe {
        X = (x.clamp(0.0, 1.0) * f64::from(W * PX)) as i32;
        Y = (y.clamp(0.0, 1.0) * f64::from(H * PX)) as i32;
    }
}

#[no_mangle]
pub extern "C" fn draw(clear: i32) {
    unsafe {
        fill(if clear != 0 { 0 } else { 1 });
        rect(0.0, 0.0, f64::from(W), f64::from(H));
        let points = &*core::ptr::addr_of!(POINTS);
        let coords = &mut *core::ptr::addr_of_mut!(DRAW);
        for color in 0..3 {
            fill(color as i32 + 2);
            let mut n = 0;
            for i in (color..N).step_by(3) {
                coords[n * 2] = points[i * 4] as f32 / PX as f32;
                coords[n * 2 + 1] = points[i * 4 + 1] as f32 / PX as f32;
                n += 1;
            }
            marks(coords.as_ptr(), n, 1.6);
        }
    }
}

#[no_mangle]
pub extern "C" fn tick(ms: f64) {
    unsafe {
        if RUNNING == 0 || ms - LAST < 15.0 { return; }
        LAST = ms;
        step(ENGINE, N as i32, X, Y, TWIST);
        draw(0);
    }
}

#[no_mangle]
pub extern "C" fn reset() {
    let mut seed = 39487u32;
    let mut next = || { seed = seed.wrapping_mul(1664525).wrapping_add(1013904223); seed };
    unsafe {
        let points = &mut *core::ptr::addr_of_mut!(POINTS);
        for p in points.chunks_exact_mut(4) {
            // Sample an ellipse in fixed point; avoid host math or float rounding differences.
            loop {
                let x = (next() >> 16) as i32 - 32768;
                let y = (next() >> 16) as i32 - 32768;
                let r2 = i64::from(x)*i64::from(x)+i64::from(y)*i64::from(y);
                if !(24_000_000..=1_073_676_289).contains(&r2) { continue; }
                p[0] = 500*PX + x*300/128;
                p[1] = 281*PX + y*228/128;
                break;
            }
            p[2] = ((next() >> 16) as i32 - 32768)*880/65536;
            p[3] = ((next() >> 16) as i32 - 32768)*880/65536;
        }
        draw(1);
    }
}

#[panic_handler] fn trap(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
