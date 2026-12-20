// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(target_arch = "wasm32", no_std)]
#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { core::arch::wasm32::unreachable() }

const MAP: [&[u8; 17]; 15] = [
 b"#################",
 b"#.....#.........#",
 b"#.a...#..###...E#",
 b"#.....#..#.#....#",
 b"#........#.#....#",
 b"###.######.###..#",
 b"#.......#.......#",
 b"#..###..#..###..#",
 b"#..#..b.#..#....#",
 b"#..#....#..#....#",
 b"#..###..#..#..c.#",
 b"#............#..#",
 b"###.######...#..#",
 b"#............#..#",
 b"#################",
];
const START: (f32,f32) = (3.5,4.35);
#[derive(Clone,Copy)]
struct Run { x:f32,y:f32,mask:u32,seconds:f32,air:f32,done:bool,failed:bool }
impl Run {
 const fn start()->Self { Self{x:START.0,y:START.1,mask:0,seconds:0.0,air:1.0,done:false,failed:false} }
 fn walk(&mut self, dx:f32,dy:f32,dt:f32) {
   if self.done || self.failed || !dt.is_finite() || !(0.0..=0.12).contains(&dt) {return;}
   self.seconds+=dt;
   let flood = flood_at(self.seconds);
   let current_depth = water_depth(flood, self.x as i32, self.y as i32);
   if dx.is_finite() && dy.is_finite() {
     let speed = 2.6 * (1.0 - current_depth * 0.42);
     let nx = self.x + dx.clamp(-1.0, 1.0) * dt * speed;
     let ny = self.y + dy.clamp(-1.0, 1.0) * dt * speed;
     if clear(nx, self.y) { self.x = nx; }
     if clear(self.x, ny) { self.y = ny; }
   }
   let depth = water_depth(flood, self.x as i32, self.y as i32);
   if depth >= 0.62 {
     self.air = (self.air - dt / 32.0).max(0.0);
     self.failed = self.air == 0.0;
   } else {
     self.air = (self.air + dt / 10.0).min(1.0);
   }
 }
 fn nearby(&self)->u32 {
   for (i,(x,y)) in [(2.5,2.5),(6.5,8.5),(14.5,10.5),(15.5,2.5)].into_iter().enumerate(){
     let dx=self.x-x;let dy=self.y-y;
     if dx*dx+dy*dy<0.83 {return (i+1) as u32;}
   } 0
 }
 fn interact(&mut self, id:u32, aligned:bool)->i32 {
   if self.done || self.failed || self.nearby()!=id {return 0;}
   match id {
    1..=3 => {
     let bit=1<<(id-1);
     if self.mask&bit!=0{return 0;}
     if !aligned{return -1;}
     self.mask|=bit;1
    }
    4 if self.mask==7 => { self.done=true;2 }
    4 => -2,
    _=>0,
   }
 }
}
fn tile_at(x:i32,y:i32)->u8 {if x<0||y<0||x>=17||y>=15 {b'#'} else {MAP[y as usize][x as usize]}}
fn flood_at(seconds: f32) -> f32 {
    ((seconds - 90.0) / 75.0).clamp(0.0, 1.0)
}
fn raised_at(x: i32, y: i32) -> bool {
    // Platforms around the consoles and lift, plus marked refuges in the halls.
    matches!((x, y),
        (2, 2) | (3, 2) | (3, 4) | (7, 4) |
        (4, 6) | (6, 8) | (7, 8) | (6, 11) | (10, 11) |
        (14, 10) | (15, 10) | (14, 7) | (14, 2) | (15, 2))
}
fn water_depth(flood: f32, x: i32, y: i32) -> f32 {
    if tile_at(x, y) == b'#' || raised_at(x, y) { return 0.0; }
    let floor = if y >= 9 { 0.0 } else if y >= 5 { 0.18 } else { 0.36 };
    (flood - floor).max(0.0)
}
fn clear(x:f32,y:f32)->bool {
    [(x-0.17,y-0.17),(x+0.17,y-0.17),(x-0.17,y+0.17),(x+0.17,y+0.17)]
       .into_iter().all(|(a,b)|tile_at(a as i32,b as i32)!=b'#')
}
// Synchronous WebAssembly instance, with no shared memory, imports, or threads.
static mut RUN: Run=Run::start();
#[no_mangle] pub extern "C" fn tile(x:i32,y:i32)->u32 {tile_at(x,y) as u32}
#[no_mangle] pub extern "C" fn reset(){unsafe{RUN=Run::start();}}
#[no_mangle] pub extern "C" fn step(dx:f32,dy:f32,dt:f32){unsafe{(*core::ptr::addr_of_mut!(RUN)).walk(dx,dy,dt);}}
#[no_mangle] pub extern "C" fn interact(id:u32,aligned:u32)->i32{unsafe{(*core::ptr::addr_of_mut!(RUN)).interact(id,aligned==1)}}
#[no_mangle] pub extern "C" fn vicinity()->u32{unsafe{(*core::ptr::addr_of!(RUN)).nearby()}}
#[no_mangle] pub extern "C" fn camera_x()->f32{unsafe{RUN.x}}
#[no_mangle] pub extern "C" fn camera_y()->f32{unsafe{RUN.y}}
#[no_mangle] pub extern "C" fn relays()->u32{unsafe{RUN.mask}}
#[no_mangle] pub extern "C" fn elapsed()->f32{unsafe{RUN.seconds}}

#[no_mangle] pub extern "C" fn flood() -> f32 { unsafe { flood_at(RUN.seconds) } }
#[no_mangle] pub extern "C" fn depth(x:i32,y:i32) -> f32 { water_depth(flood(), x, y) }
#[no_mangle] pub extern "C" fn raised(x:i32,y:i32) -> u32 { raised_at(x,y) as u32 }
#[no_mangle] pub extern "C" fn air() -> f32 { unsafe { RUN.air } }
#[no_mangle] pub extern "C" fn failed() -> u32 { unsafe { RUN.failed as u32 } }

#[cfg(test)]
mod test{
 use super::*;
 #[test]fn geometry_reaches_every_objective(){
   let mut done=std::collections::HashSet::new();let mut queue=std::collections::VecDeque::from([(2,13)]);
   while let Some((x,y))=queue.pop_front(){if tile_at(x,y)==b'#'||!done.insert((x,y)){continue}
      queue.extend([(x+1,y),(x-1,y),(x,y+1),(x,y-1)]);}
   for p in [(2,2),(6,8),(14,10),(15,2)]{assert!(done.contains(&p),"{p:?}");}
 }
 #[test]fn rejects_remote_and_missed_tune_and_requires_all_relays(){
   let mut r=Run::start(); assert_eq!(r.interact(1,true),0);
   r.x=15.5;r.y=2.5;assert_eq!(r.interact(4,true),-2);
   for (id,x,y) in [(1,2.5,2.5),(2,6.5,8.5),(3,14.5,10.5)] {
    r.x=x;r.y=y;assert_eq!(r.interact(id,false),-1);assert_eq!(r.interact(id,true),1);
    assert_eq!(r.interact(id,true),0);
   }
   r.x=15.5;r.y=2.5; assert_eq!(r.interact(4,true),2);assert!(r.done);
   let time=r.seconds;r.walk(1.0,1.0,0.1);assert_eq!(r.seconds,time);
 }
 #[test]fn stops_at_wall_and_rejects_bad_delta(){let mut r=Run::start();
    for _ in 0..60 {r.walk(-1.0,0.0,0.1);}assert!((1.1..1.5).contains(&r.x));
    let x=r.x; r.walk(1.0,0.0,f32::NAN);assert_eq!(r.x,x);
 }
 #[test] fn flood_ramps_unevenly_after_grace(){
    let mut r=Run::start(); r.x=11.5; r.y=11.5;
    for _ in 0..890 { r.walk(0.0,0.0,0.1); }
    assert_eq!(flood_at(r.seconds),0.0);
    assert_eq!(r.air,1.0);
    for _ in 0..110 { r.walk(0.0,0.0,0.1); }
    let f=flood_at(r.seconds);
    assert!((0.12..0.15).contains(&f));
    assert_eq!(water_depth(f,11,11),f);
    assert_eq!(water_depth(f,11,2),0.0);
    assert_eq!(water_depth(1.0,6,8),0.0);
    assert_eq!(water_depth(1.0,0,0),0.0);
 }
 #[test] fn deep_water_slows_drains_and_recovers_then_fails(){
    let mut r=Run::start(); r.x=11.5; r.y=11.5; r.seconds=165.0;
    let mut dry = r; dry.seconds=0.0;
    r.walk(1.0,0.0,0.1); dry.walk(1.0,0.0,0.1);
    assert!(r.x<dry.x);
    for _ in 0..120 { r.walk(0.0,0.0,0.1); }
    assert!((0.60..0.65).contains(&r.air));
    r.x=10.5; r.y=11.5;
    for _ in 0..45 { r.walk(0.0,0.0,0.1); }
    assert_eq!(r.air,1.0);
    r.x=11.5;
    for _ in 0..321 { r.walk(0.0,0.0,0.1); }
    assert!(r.failed);
    let time=r.seconds; r.walk(-1.0,0.0,0.1); assert_eq!(time,r.seconds);
    assert_eq!(r.interact(4,true),0);
    r=Run::start(); assert_eq!(r.air,1.0); assert_eq!(r.seconds,0.0); assert!(!r.failed);
 }
 #[test] fn can_win_when_flooded(){
    let mut r=Run::start(); r.seconds=200.0;
    for (id,x,y) in [(1,2.5,2.5),(2,6.5,8.5),(3,14.5,10.5),(4,15.5,2.5)] {
       r.x=x; r.y=y; r.walk(0.0,0.0,0.1);
       assert_eq!(r.interact(id,true), if id==4 {2} else {1});
    }
    assert!(r.done); assert!(!r.failed); assert_eq!(r.air,1.0);
 }

}
