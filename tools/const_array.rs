// Only scalar const items are lowered.

const STEPS: [u32; 2] = [1, 2];

pub fn first() -> u32 {
    STEPS[0]
}
