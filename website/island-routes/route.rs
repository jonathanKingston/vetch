#![no_std]

const W: usize = 32;
const H: usize = 20;
const N: usize = W * H;
const INF: u32 = u32::MAX;
static mut TERRAIN: [u8; N] = [0; N];
static mut PATH: [u16; N] = [0; N];
static mut EXPLORED: [u8; N] = [0; N];

#[no_mangle] pub extern "C" fn terrain_ptr() -> *mut u8 { core::ptr::addr_of_mut!(TERRAIN).cast() }
#[no_mangle] pub extern "C" fn path_ptr() -> *mut u16 { core::ptr::addr_of_mut!(PATH).cast() }
#[no_mangle] pub extern "C" fn explored_ptr() -> *mut u8 { core::ptr::addr_of_mut!(EXPLORED).cast() }

// Return route length; zero means no route. Terrain zero blocks a cell.
#[no_mangle] pub extern "C" fn solve(start: usize, end: usize, weighted: u32) -> u32 {
    let terrain = unsafe { &*core::ptr::addr_of!(TERRAIN) };
    let path = unsafe { &mut *core::ptr::addr_of_mut!(PATH) };
    let explored = unsafe { &mut *core::ptr::addr_of_mut!(EXPLORED) };
    explored.fill(0);
    if start >= N || end >= N || terrain[start] == 0 || terrain[end] == 0 { return 0; }
    let mut costs = [INF; N];
    let mut previous = [0usize; N];
    costs[start] = 0;
    loop {
        let mut node = N;
        let mut cost = INF;
        for n in 0..N {
            if explored[n] == 0 && costs[n] < cost { node = n; cost = costs[n]; }
        }
        if node == N { return 0; }
        explored[node] = 1;
        if node == end { break; }
        let (x, y) = (node % W, node / W);
        for next in [
            if x > 0 { node - 1 } else { N },
            if x + 1 < W { node + 1 } else { N },
            if y > 0 { node - W } else { N },
            if y + 1 < H { node + W } else { N },
        ] {
            if next == N || terrain[next] == 0 { continue; }
            let via = cost + if weighted == 0 { 1 } else { terrain[next] as u32 };
            if via < costs[next] { costs[next] = via; previous[next] = node; }
        }
    }
    let mut n = end;
    let mut len = 0;
    loop {
        path[len] = n as u16;
        len += 1;
        if n == start { return len as u32; }
        n = previous[n];
    }
}
#[panic_handler] fn trap(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
