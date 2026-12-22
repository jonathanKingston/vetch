#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Mode {
    First = 7,
    Last = u32::MAX,
}

pub struct View {
    pub sequence: u32,
    pub mode: Mode,
}

pub fn select(last: bool, sequence: u32) -> View {
    let mode = if last { Mode::Last } else { Mode::First };
    View { sequence, mode }
}
