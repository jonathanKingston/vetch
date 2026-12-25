#![no_std]
#[panic_handler] fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
mod fixed;
#[no_mangle] pub extern "C" fn render(sample:u32,previous:u32,amount:u32)->u32 {fixed::low_pass(sample,previous,amount)}
