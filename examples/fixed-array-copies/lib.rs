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
