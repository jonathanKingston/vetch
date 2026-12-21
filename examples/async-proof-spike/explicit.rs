// Phase: 0 fresh, 1 waiting, 2 completed, 3 cancelled.
// Event: 0 poll, 1 ready, 2 cancel. Ignore other events.
pub fn step(phase: u8, event: u8) -> u8 {
    if phase == 0 && event == 0 {
        1
    } else if phase == 1 && event == 1 {
        2
    } else if (phase == 0 || phase == 1) && event == 2 {
        3
    } else {
        phase
    }
}
