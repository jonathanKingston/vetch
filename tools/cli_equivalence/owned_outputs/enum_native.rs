mod returned_enum;
fn main() {
    for last in [false, true] {
        for sequence in [0, u32::MAX] {
            let row = returned_enum::select(last, sequence);
            println!(
                "{{\"sequence\":{},\"mode\":{}}}",
                row.sequence, row.mode as u32
            );
        }
    }
}
