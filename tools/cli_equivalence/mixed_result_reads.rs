pub struct Sample { pub tag:u32, pub active:bool }
pub fn flag(x:Result<u32,bool>,k:u32)->u32{ match x {Ok(n)=>n+k,Err(_)=>k} }
pub fn at(v:&Vec<u32>,i:u32)->u32{ v[i as usize] }
