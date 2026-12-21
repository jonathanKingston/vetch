//! A single-threaded, one-shot signal. Each receiver has one owner and its
//! paired sender can deliver a payload only while a poll is waiting.
#![forbid(unsafe_code)]

use std::{
    cell::{Cell, RefCell},
    future::Future,
    pin::Pin,
    rc::Rc,
    task::{Context, Poll, Waker},
};

#[derive(Default)]
struct Shared {
    registration: RefCell<Option<Waker>>,
    payload: Cell<Option<u32>>,
    starts: Cell<usize>,
    ends: Cell<usize>,
    drops: Cell<usize>,
}

pub struct Sender(Rc<Shared>);

pub struct Receiver {
    shared: Rc<Shared>,
    completed: bool,
}

pub fn channel() -> (Sender, Receiver) {
    let shared = Rc::new(Shared::default());
    (
        Sender(shared.clone()),
        Receiver {
            shared,
            completed: false,
        },
    )
}

/// Suspension starts at first registration. Dropping an unpolled receiver
/// counts as disposal but creates no suspension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lifecycle {
    pub suspension_starts: usize,
    pub suspension_drops: usize,
    pub receiver_drops: usize,
    pub registered: bool,
    pub has_payload: bool,
}

impl Sender {
    pub fn lifecycle(&self) -> Lifecycle {
        Lifecycle {
            suspension_starts: self.0.starts.get(),
            suspension_drops: self.0.ends.get(),
            receiver_drops: self.0.drops.get(),
            registered: self.0.registration.borrow().is_some(),
            has_payload: self.0.payload.get().is_some(),
        }
    }

    pub fn fire(&self, payload: u32) -> bool {
        // Publish the value and release the registration before calling user
        // code. A second fire cannot overwrite a pending delivery.
        let Some(waker) = self.0.registration.take() else {
            return false;
        };
        self.0.payload.set(Some(payload));
        waker.wake_by_ref();
        true
    }
}

impl Future for Receiver {
    type Output = u32;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        assert!(!self.completed, "receiver polled after completion");
        if let Some(value) = self.shared.payload.take() {
            self.completed = true;
            return Poll::Ready(value);
        }
        let previous = self.shared.registration.replace(Some(cx.waker().clone()));
        if previous.is_none() {
            self.shared.starts.set(self.shared.starts.get() + 1);
        }
        Poll::Pending
    }
}

impl Drop for Receiver {
    fn drop(&mut self) {
        let previous = self.shared.registration.take();
        self.shared.payload.set(None);
        if self.shared.starts.get() != 0 {
            self.shared.ends.set(self.shared.ends.get() + 1);
        }
        self.shared.drops.set(self.shared.drops.get() + 1);
        drop(previous);
    }
}
