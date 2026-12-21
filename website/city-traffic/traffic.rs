#![cfg_attr(target_arch = "wasm32", no_std)]
// One fixed-size grid. Roads use a NESW bitmask; cars retain direction and age.
const W: usize = 20;
const H: usize = 14;
const N: usize = W*H;
static mut ROAD: [u8;N] = [0;N];
static mut CAR: [u8;N] = [0;N];
static mut AGE: [u16;N] = [0;N];
static mut SIGNAL: [u8;N] = [0;N];
static mut TICK: u32 = 0;
static mut DONE: u32 = 0;

#[no_mangle] pub extern "C" fn roads()->*mut u8 {core::ptr::addr_of_mut!(ROAD).cast()}
#[no_mangle] pub extern "C" fn signals()->*mut u8 {core::ptr::addr_of_mut!(SIGNAL).cast()}
#[no_mangle] pub extern "C" fn cars()->*mut u8 {core::ptr::addr_of_mut!(CAR).cast()}
#[no_mangle] pub extern "C" fn waits()->*mut u16 {core::ptr::addr_of_mut!(AGE).cast()}
#[no_mangle] pub extern "C" fn crossed()->u32 {unsafe {DONE}}
#[no_mangle] pub extern "C" fn clock()->u32 {unsafe {TICK}}
#[no_mangle] pub extern "C" fn reset(){unsafe {
    *core::ptr::addr_of_mut!(CAR)=[0;N];*core::ptr::addr_of_mut!(AGE)=[0;N]; TICK=0; DONE=0;
}}
fn neighbor(i:usize,d:usize)->usize {
   let x=i%W;let y=i/W;
   match d {0 if y>0=>i-W,1 if x<W-1=>i+1,2 if y<H-1=>i+W,3 if x>0=>i-1,_=>N}
}
fn color(t:u32,p:u32,per:u32,green:u32)->bool {(t+if p==2{per/2}else{0})%per<green}
#[no_mangle]
pub extern "C" fn step(period:u32,green:u32,demand:u32)->u32 {unsafe{
    let period=period.clamp(4,64);let green=green.clamp(1,period-1);
    let road=&*core::ptr::addr_of!(ROAD); let sig=&*core::ptr::addr_of!(SIGNAL);
    let car=&mut *core::ptr::addr_of_mut!(CAR);let age=&mut *core::ptr::addr_of_mut!(AGE);
    let mut next=[0;N];let mut waits=[0u16;N];let mut waiting=0; let tick=TICK;
    for i in 0..N {
        if car[i]==0||road[i]==0{continue}
        let d=(car[i]-1) as usize;
        let mut legal=usize::from(road[i]&15)&!(1<<((d+2)%4));
        if legal==0{legal=usize::from(road[i]&15);}
        let turn=tick.wrapping_add((i*7) as u32)%11==0;
        let dir=if legal&(1<<d)!=0&&!turn {d} else if legal!=0 {
            let rotated=(d+1)%4;
            (0..4).map(|o|(rotated+o)%4).find(|&p| legal&(1<<p)!=0).unwrap_or(d)
        } else {d};
        let j=neighbor(i,dir);
        if j==N {
            DONE=DONE.saturating_add(1);continue;
        }
        let allowed=sig[j]==0||color(tick,u32::from(sig[j]),period,green)==(dir%2==1);
        if j<N&&allowed&&car[j]==0&&next[j]==0&&road[j]!=0 {
            next[j]=(dir+1) as u8;
        }else{
            next[i]=car[i];waits[i]=age[i].saturating_add(1);waiting+=1;
        }
    }
    for i in 0..N { if next[i]!=0 || road[i]==0 {continue}
        let sample=tick.wrapping_mul(0x9e3779b9).wrapping_add((i as u32).wrapping_mul(0x45d9f3b));
        if (sample.rotate_left((i%17) as u32)>>25) >= demand.min(100)*128/100 {continue;}
        for d in 0..4 { if neighbor(i,(d+2)%4)==N && road[i]&(1<<d)!=0 {
            next[i]=(d+1) as u8;break;
        }}
    }
    *car=next;*age=waits; TICK=TICK.wrapping_add(1); waiting
}}

// Each experiment owns a separate instance and never touches the live map.
static mut TRIAL_PEAK: u32 = 0;
static mut TRIAL_TOTAL: u32 = 0;
#[no_mangle]
pub extern "C" fn trial_peak() -> u32 { unsafe { TRIAL_PEAK } }
#[no_mangle]
pub extern "C" fn trial_total() -> u32 { unsafe { TRIAL_TOTAL } }
#[no_mangle]
pub extern "C" fn trial(period: u32, green: u32, demand: u32, staggered: bool, ticks: u32) -> u32 {
    unsafe {
        for (i, light) in (&mut *core::ptr::addr_of_mut!(SIGNAL)).iter_mut().enumerate() {
            if *light != 0 {
                *light = if staggered && (i % W + i / W) % 2 != 0 { 2 } else { 1 };
            }
        }
    }
    reset();
    let mut peak = 0;
    let mut total = 0;
    for _ in 0..ticks.min(240) {
        let waiting = step(period, green, demand);
        peak = peak.max(waiting);
        total += waiting;
    }
    unsafe { TRIAL_PEAK = peak; TRIAL_TOTAL = total; }
    crossed()
}

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn trap(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
