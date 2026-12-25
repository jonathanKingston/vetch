// Private to a single-threaded Wasm instance. JS writes [key | message] and
// copies the first 32 bytes back after the call. No host imports or reentry.
#![cfg(target_arch = "wasm32")]

const CAP: usize = 1_000_000 + 256;
static mut BUFFER: [u8; CAP] = [0; CAP];

#[no_mangle]
pub extern "C" fn buffer() -> *mut u8 {
    std::ptr::addr_of_mut!(BUFFER).cast()
}

#[no_mangle]
pub extern "C" fn run(mac: u32, k: usize, n: usize) {
    assert!(k <= 256 && n <= CAP - 256);
    // SAFETY: BUFFER has CAP bytes and the single-threaded fixture never
    // reenters run or accesses its JS view during this call.
    let data = unsafe { std::slice::from_raw_parts_mut(buffer(), CAP) };
    let (key, msg) = data[..k + n].split_at(k);
    #[cfg(feature = "rustcrypto")]
    let result = if mac != 0 {
        upstream::hmac256(key, msg)
    } else {
        upstream::sha256(msg)
    };
    #[cfg(not(feature = "rustcrypto"))]
    let result: Vec<u8> = {
        let widen = |s: &[u8]| s.iter().map(|&b| u32::from(b)).collect::<Vec<_>>();
        let words = if mac != 0 {
            portable::hmac256(&widen(key), &widen(msg))
        } else {
            portable::sha256(&widen(msg))
        };
        words.into_iter().map(|x| x as u8).collect()
    };
    data[..32].copy_from_slice(&result);
}
