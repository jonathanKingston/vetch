#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[no_mangle]
pub extern "C" fn low_pass(sample: f32, previous: f32, amount: f32) -> f32 {
    previous + amount * (sample - previous)
}
