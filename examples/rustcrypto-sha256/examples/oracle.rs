// Compare arbitrary chaining states with RustCrypto's public compression API.
use sha2::{compress256, digest::generic_array::GenericArray, Digest, Sha256};

fn main() {
    for n in [0, 1, 2, 3, 7, 19, 41] {
        let mut word = n as u32;
        let mut next = || {
            word = word.wrapping_mul(1664525).wrapping_add(1013904223);
            word
        };
        let mut state: [u32; 8] = std::array::from_fn(|_| next());
        let input = state;
        let bytes: Vec<[u8; 64]> = (0..n)
            .map(|_| std::array::from_fn(|_| (next() >> 24) as u8))
            .collect();
        let blocks: Vec<_> = bytes
            .iter()
            .map(|b| GenericArray::clone_from_slice(b))
            .collect();
        compress256(&mut state, &blocks);
        println!("[{input:?},{bytes:?},{state:?}]");
    }
    assert_eq!(Sha256::digest(b"abc")[0], 0xba);
}
