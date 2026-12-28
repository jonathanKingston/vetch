// Mutate a copy and ensure a later read still sees the original value.
pub fn words(input: &[u32; 2], output: &mut [u32; 2]) -> u32 {
    let mut tmp = *input;
    tmp[1] = tmp[0];
    tmp[0] = 42;
    *output = tmp;
    input[1]
}

pub fn bytes(input: &[u8; 2], output: &mut [u8; 2]) -> u32 {
    let mut tmp = *input;
    tmp[0] = tmp[1];
    *output = tmp;
    input[0] as u32
}

// A later out-of-bounds access must not roll back an earlier write.
pub fn write_then_index(output: &mut [u32; 2], index: u32) -> u32 {
    output[0] = 13;
    output[index as usize]
}

#[test]
fn visible_write_before_panic() {
    let mut output = [1, 2];
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        write_then_index(&mut output, 2)
    }))
    .is_err());
    assert_eq!(output, [13, 2]);
}
