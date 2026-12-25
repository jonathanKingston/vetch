#[no_mangle]
pub extern "C" fn low_pass(sample: f64, previous: f64, amount: f64) -> f64 {
    previous + amount * (sample - previous)
}
