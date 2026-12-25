fn product(mut a: u32, b: u32) -> u32 { let mut q = 0;
 if a > 4095 { a -= 4096; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 2047 { a -= 2048; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 1023 { a -= 1024; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 511 { a -= 512; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 255 { a -= 256; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 127 { a -= 128; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 63 { a -= 64; let mut p = b; p += p; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 31 { a -= 32; let mut p = b; p += p; p += p; p += p; p += p; p += p; q += p; }
 if a > 15 { a -= 16; let mut p = b; p += p; p += p; p += p; p += p; q += p; }
 if a > 7 { a -= 8; let mut p = b; p += p; p += p; p += p; q += p; }
 if a > 3 { a -= 4; let mut p = b; p += p; p += p; q += p; }
 if a > 1 { a -= 2; let mut p = b; p += p; q += p; }
 if a > 0 { a -= 1; let mut p = b; q += p; }
q }
fn scale(mut x: u32) -> u32 { let mut q=0;
 if x > 134217727 {x -= 134217728; q += 32768;}
 if x > 67108863 {x -= 67108864; q += 16384;}
 if x > 33554431 {x -= 33554432; q += 8192;}
 if x > 16777215 {x -= 16777216; q += 4096;}
 if x > 8388607 {x -= 8388608; q += 2048;}
 if x > 4194303 {x -= 4194304; q += 1024;}
 if x > 2097151 {x -= 2097152; q += 512;}
 if x > 1048575 {x -= 1048576; q += 256;}
 if x > 524287 {x -= 524288; q += 128;}
 if x > 262143 {x -= 262144; q += 64;}
 if x > 131071 {x -= 131072; q += 32;}
 if x > 65535 {x -= 65536; q += 16;}
 if x > 32767 {x -= 32768; q += 8;}
 if x > 16383 {x -= 16384; q += 4;}
 if x > 8191 {x -= 8192; q += 2;}
 if x > 4095 {x -= 4096; q += 1;}
q }
pub fn low_pass(sample:u32, previous:u32, amount:u32)->u32 {
let abs = if previous > sample { previous - sample } else { sample - previous };
let delta=scale(product(amount,abs));
if previous > sample { previous - delta } else { previous + delta }
}
pub fn stream(_bytes:&[u8],sample:u32, previous:u32, amount:u32)->u32 {low_pass(sample,previous,amount)}
