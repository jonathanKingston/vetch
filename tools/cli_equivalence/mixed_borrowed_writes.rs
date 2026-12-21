pub fn put(v:&mut Vec<bool>,n:bool){ v.push(n) }
pub struct Sample { pub tag:u32, pub active:bool }
pub fn addr(x:&mut Sample,y:&Sample){x.tag=y.tag}
