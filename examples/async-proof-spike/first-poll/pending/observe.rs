pub fn observe(x: u32, start: bool, resume: bool) -> subject::Trace {
    subject::drive(x, start, resume)
}
