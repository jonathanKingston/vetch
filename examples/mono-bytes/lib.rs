trait Pair {
    fn pair(self) -> [u8; 2];
}

impl Pair for u8 {
    fn pair(self) -> [u8; 2] {
        [self, self]
    }
}

fn twice<T: Pair>(value: T) -> [u8; 2] {
    value.pair()
}

pub fn first(input: &[u8]) -> [u8; 2] {
    if input.is_empty() {
        [0, 0]
    } else {
        twice(input[0])
    }
}
