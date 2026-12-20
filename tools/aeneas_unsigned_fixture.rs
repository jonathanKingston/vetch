//! Fixed-width source fixture; no pointer-width inference is needed or claimed.
pub fn byte_identity(value:u8)->u8 { value }
pub fn byte_constant()->u8 { 255 }
pub fn widen(value:u8)->u32 { value as u32 }
pub fn narrow(value:u32)->u8 { value as u8 }
pub fn byte_equal(a:u8,b:u8)->bool { a==b }
pub fn byte_different(a:u8,b:u8)->bool { a!=b }
pub fn byte_less(a:u8,b:u8)->bool { a<b }
pub fn byte_less_equal(a:u8,b:u8)->bool { a<=b }
pub fn byte_greater(a:u8,b:u8)->bool { a>b }
pub fn byte_greater_equal(a:u8,b:u8)->bool { a>=b }
fn private_narrow(value:u32)->u8 { value as u8 }
pub fn call_narrow(value:u32)->u32 { private_narrow(value) as u32 }
pub struct Snapshot {pub small:u8,pub wide:u32}
pub fn snapshot(value:u8)->Snapshot {Snapshot{small:value,wide:value as u32}}
// Named before checked u8 arithmetic was certified; u8 shifts are still refused.
pub fn unsupported_add(a:u8,b:u8)->u8 {a<<b}
pub fn unsupported_usize(value:usize)->usize {value}
pub fn unsupported_signed(value:u32)->i32 {value as i32}
