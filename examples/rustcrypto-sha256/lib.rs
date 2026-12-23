use sha2::{Digest, Sha256};

#[no_mangle]
pub fn sha256(message: &[u8]) -> [u8; 32] {
    Sha256::digest(message).into()
}
