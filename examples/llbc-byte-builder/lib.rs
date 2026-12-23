use generic_array::{GenericArray, typenum::U16};

pub fn build(input: &[u8]) -> [u8; 16] {
    let mut result = GenericArray::<u8, U16>::default();
    if !input.is_empty() {
        result[3] = input[0];
    }
    result.into()
}
