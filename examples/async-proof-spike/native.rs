#![allow(dead_code)]
mod explicit;

use std::cell::Cell;
use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};

#[test]
fn bounded_native_traces_agree() {
    fn replay(mut code: usize, len: usize) {
        let ready = Cell::new(false);
        let completed = Cell::new(0_u8);
        struct DropCount<'a>(&'a Cell<u8>);
        impl Drop for DropCount<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let drops = Cell::new(0_u8);
        let guard = DropCount(&drops);
        let mut task = Some(Box::pin(async {
            let _guard = guard;
            poll_fn(|_| {
                if ready.get() {
                    Poll::Ready(())
                } else {
                    Poll::Pending
                }
            })
            .await;
            completed.set(completed.get() + 1);
        }));
        let mut abstract_phase = 0;
        let mut native_phase = 0;
        let mut cx = Context::from_waker(Waker::noop());
        for _ in 0..len {
            let event = (code % 3) as u8;
            code /= 3;
            abstract_phase = explicit::step(abstract_phase, event);
            match (native_phase, event) {
                (0 | 1, 2) => {
                    drop(task.take());
                    native_phase = 3;
                }
                (0 | 1, 0) | (1, 1) => {
                    if event == 1 {
                        ready.set(true);
                    }
                    native_phase = match task.as_mut().unwrap().as_mut().poll(&mut cx) {
                        Poll::Pending => 1,
                        Poll::Ready(()) => {
                            drop(task.take());
                            2
                        }
                    };
                }
                _ => {} // The adapter doesn't poll terminal futures.
            }
            assert_eq!(native_phase, abstract_phase);
            assert_eq!(completed.get(), u8::from(native_phase == 2));
            assert_eq!(
                drops.get(),
                u8::from(native_phase == 2 || native_phase == 3)
            );
        }
    }
    for len in 0..=7 {
        for code in 0..3_usize.pow(len as u32) {
            replay(code, len);
        }
    }
}
