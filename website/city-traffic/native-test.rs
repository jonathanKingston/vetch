#[path="traffic.rs"]mod traffic;
fn main(){
 use traffic::*;
 let r=unsafe{std::slice::from_raw_parts_mut(roads(),280)};
 let s=unsafe{std::slice::from_raw_parts_mut(signals(),280)};
 for variant in 0..6 {
  reset();
  for i in 0..280 {
   let x=i%20;let y=i/20;
   let horizontal=[3,6,10].contains(&y)&&!(variant%2==1&&x==8&&y==6);
   let vertical=[5,10,15].contains(&x);
   r[i]=(if horizontal{if y%4<3{2}else{8}}else{0})|(if vertical{if x%4<2{4}else{1}}else{0});
   s[i]=if horizontal&&vertical&&variant>0{1+((x+y)%2) as u8}else{0};
  }
  for i in 0..220 {
   let p=4+(i/30+variant*6)%29;let g=1+(i/20)%p; let demand=(variant*16+i/50*3)%101;
   let waiting=step(p,g,demand);
   let c=unsafe{std::slice::from_raw_parts(cars(),280)};let a=unsafe{std::slice::from_raw_parts(waits(),280)};
   let mut hash=2166136261u32;
   for j in 0..280 {hash=(hash^(u32::from(c[j])+u32::from(a[j])*8)).wrapping_mul(16777619)}
   println!("{variant}:{i}:{waiting}:{}:{}:{hash}",clock(),crossed());
  }
 }
}
