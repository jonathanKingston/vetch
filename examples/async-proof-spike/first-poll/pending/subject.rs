mod original;
use std::task::{Context, Poll, Waker};
pub enum Trace {
    Before,
    Once(Poll<u32>),
    Twice(Poll<u32>, Poll<u32>),
}
pub fn drive(x: u32, start: bool, resume: bool) -> Trace {
    let future = original::with_pending(x);
    if !start {
        return Trace::Before;
    }
    let mut pinned = core::pin::pin!(future);
    let first = pinned
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()));
    if !resume {
        return Trace::Once(first);
    }
    let second = pinned.poll(&mut Context::from_waker(Waker::noop()));
    Trace::Twice(first, second)
}
