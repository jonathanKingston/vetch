fn div_256(v: u32) -> u32 { let mut x=v; let mut q=0;
 if x > 524287 {x -= 524288; q += 2048;}
 if x > 262143 {x -= 262144; q += 1024;}
 if x > 131071 {x -= 131072; q += 512;}
 if x > 65535 {x -= 65536; q += 256;}
 if x > 32767 {x -= 32768; q += 128;}
 if x > 16383 {x -= 16384; q += 64;}
 if x > 8191 {x -= 8192; q += 32;}
 if x > 4095 {x -= 4096; q += 16;}
 if x > 2047 {x -= 2048; q += 8;}
 if x > 1023 {x -= 1024; q += 4;}
 if x > 511 {x -= 512; q += 2;}
 if x > 255 {x -= 256; q += 1;}
 q }
fn div_220(v: u32) -> u32 { let mut x=v; let mut q=0;
 if x > 225279 {x -= 225280; q += 1024;}
 if x > 112639 {x -= 112640; q += 512;}
 if x > 56319 {x -= 56320; q += 256;}
 if x > 28159 {x -= 28160; q += 128;}
 if x > 14079 {x -= 14080; q += 64;}
 if x > 7039 {x -= 7040; q += 32;}
 if x > 3519 {x -= 3520; q += 16;}
 if x > 1759 {x -= 1760; q += 8;}
 if x > 879 {x -= 880; q += 4;}
 if x > 439 {x -= 440; q += 2;}
 if x > 219 {x -= 220; q += 1;}
 q }
fn div_5600(v: u32) -> u32 { let mut x=v; let mut q=0;
 if x > 5734399 {x -= 5734400; q += 1024;}
 if x > 2867199 {x -= 2867200; q += 512;}
 if x > 1433599 {x -= 1433600; q += 256;}
 if x > 716799 {x -= 716800; q += 128;}
 if x > 358399 {x -= 358400; q += 64;}
 if x > 179199 {x -= 179200; q += 32;}
 if x > 89599 {x -= 89600; q += 16;}
 if x > 44799 {x -= 44800; q += 8;}
 if x > 22399 {x -= 22400; q += 4;}
 if x > 11199 {x -= 11200; q += 2;}
 if x > 5599 {x -= 5600; q += 1;}
 q }
fn product(a:u32,b:u32)->u32 {
    let mut x=a; let mut q=0;
if x > 31 {x -= 32; let mut p=b;p += p;p += p;p += p;p += p;p += p;q += p;}
if x > 15 {x -= 16; let mut p=b;p += p;p += p;p += p;p += p;q += p;}
if x > 7 {x -= 8; let mut p=b;p += p;p += p;p += p;q += p;}
if x > 3 {x -= 4; let mut p=b;p += p;p += p;q += p;}
if x > 1 {x -= 2; let mut p=b;p += p;q += p;}
if x > 0 {x -= 1; let mut p=b;q += p;}
q }
pub fn axis(p:u32,c:u32,other_p:u32,other_c:u32,v:u32,spin:u32,max:u32)->u32 {
    let va=if v<3100 {3100-v} else {v-3100};
    let va2=va+va; let va4=va2+va2; let va8=va4+va4;
    let va16=va8+va8; let va32=va16+va16; let va64=va32+va32;
    let va128=va64+va64; let va256=va128+va128;
    let a=div_256(va256-va8);
    let b=if p>c {div_220(p-c)} else {div_220(c-p)};
    let od=if other_p>other_c {other_p-other_c} else {other_c-other_p};
    let sp=if spin<32 {32-spin} else {spin-32};
    let d=div_5600(product(sp,od));
    let t=if v<3100 {10000-a} else {10000+a};
    let t=if p>c {t-b} else {t+b};
    let t=if (other_p>other_c)==(spin<32) {t+d} else {t-d};
    if t<10000 {
       let mut mag=10000-t;
       if mag>3100 {mag=3100;}
       if p<mag {3100+div_256(mul_128(mag))}
       else {pack(p-mag,3100-mag)}
    } else {
       let mut mag=t-10000;
       if mag>3100 {mag=3100;}
       if p+mag>max {pack(max,3100-div_256(mul_128(mag)))}
       else {pack(p+mag,3100+mag)}
    }
}
fn mul_128(v:u32)->u32 {let a=v+v;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;a+a}

fn pack(p:u32,v:u32)->u32 {let a=p+p;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;let a=a+a;a+v}
