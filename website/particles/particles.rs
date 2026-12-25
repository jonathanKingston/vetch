// Particle state: x, y, vx, vy in fixed-point units (256 units / pixel).
const MAX: usize = 4096;
static mut STATE: [i32; MAX*4] = [0; MAX*4];

#[no_mangle]
pub extern "C" fn state() -> *mut i32 {
    core::ptr::addr_of_mut!(STATE).cast()
}

#[no_mangle]
pub extern "C" fn step(count: u32, cx: i32, cy: i32, spin: i32) {
    let cx = cx.clamp(0, 256000);
    let cy = cy.clamp(0, 144000);
    let spin = spin.clamp(-32, 32);
    for i in 0..count.min(MAX as u32) as usize {
        // Callers supply bounded state in the exported Wasm memory.
        let p = unsafe { core::slice::from_raw_parts_mut(state().add(i * 4), 4) };
        let dx = cx - p[0].clamp(0, 256000);
        let dy = cy - p[1].clamp(0, 144000);
        p[2] = (p[2].clamp(-3100,3100)*248/256 + dx/220 - dy*spin/5600).clamp(-3100,3100);
        p[3] = (p[3].clamp(-3100,3100)*248/256 + dy/220 + dx*spin/5600).clamp(-3100,3100);
        p[0] = p[0].clamp(0,256000) + p[2];
        p[1] = p[1].clamp(0,144000) + p[3];
        if !(0..=256000).contains(&p[0]) { p[0] = p[0].clamp(0,256000); p[2] = -p[2]/2; }
        if !(0..=144000).contains(&p[1]) { p[1] = p[1].clamp(0,144000); p[3] = -p[3]/2; }
    }
}
