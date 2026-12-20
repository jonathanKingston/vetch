mod aeneas_literal_bytes;

use aeneas_literal_bytes::{at_max, bytes_head, large, second, table_arg, table_const};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let calls: [fn(&[u8]) -> u32; 4] = [bytes_head, second, large, at_max];
    for bytes in [
        &[][..],
        &[0][..],
        &[255][..],
        &[0, 255][..],
        &[255, 1, 2][..],
    ] {
        for f in calls {
            match panic::catch_unwind(|| f(bytes)) {
                Ok(n) => println!("{n}"),
                Err(_) => println!("panic"),
            }
        }
    }
    println!("{}", table_const());
    for x in [0, 3, 8, 13, u32::MAX] {
        println!("{}", table_arg(x));
    }
}
