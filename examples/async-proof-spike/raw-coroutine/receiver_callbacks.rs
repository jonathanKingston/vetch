//! Observe the host at callback and last-waker release, while the future still owns its receivers.
#![forbid(unsafe_code)]

#[path = "../controlled.rs"]
mod controlled;
#[path = "../sequence.rs"]
mod sequence;

use std::{
    cell::RefCell,
    future::Future,
    pin::Pin,
    rc::Rc,
    sync::Arc,
    task::{Context, Poll, Wake, Waker},
};
use vetch_async_host::{Lifecycle, Sender, channel};

#[derive(Debug, Eq, PartialEq)]
enum State {
    Fresh,
    Waiting,
    Delivered,
    UnpolledDrop,
    Released,
    Unexpected(Lifecycle),
}
use State::*;

#[derive(Debug, Eq, PartialEq)]
enum Event {
    Notify(usize),
    LastRef(usize),
}
use Event::*;

thread_local! {
    static SENDERS: RefCell<Vec<Rc<Sender>>> = const { RefCell::new(Vec::new()) };
    static EVENTS: RefCell<Vec<(Event, Vec<State>)>> = const { RefCell::new(Vec::new()) };
}

fn states() -> Vec<State> {
    SENDERS.with_borrow(|senders| {
        senders
            .iter()
            .map(|s| {
                let l = s.lifecycle();
                match (
                    l.suspension_starts,
                    l.suspension_drops,
                    l.receiver_drops,
                    l.registered,
                    l.has_payload,
                ) {
                    (0, 0, 0, false, false) => Fresh,
                    (1, 0, 0, true, false) => Waiting,
                    (1, 0, 0, false, true) => Delivered,
                    (0, 0, 1, false, false) => UnpolledDrop,
                    (1, 1, 1, false, false) => Released,
                    _ => Unexpected(l),
                }
            })
            .collect()
    })
}

struct Probe(usize);
impl Wake for Probe {
    fn wake(self: Arc<Self>) {
        panic!("unexpected consuming wake");
    }
    fn wake_by_ref(self: &Arc<Self>) {
        let observed = states();
        let detached = observed
            .iter()
            .all(|s| !matches!(s, Waiting | Unexpected(_)));
        EVENTS.with_borrow_mut(|events| events.push((Notify(self.0), observed)));
        // Avoid recursive delivery if a faulty sender still has a waker.
        if detached {
            SENDERS.with_borrow(|senders| assert!(senders.iter().all(|s| !s.fire(99))));
        }
    }
}
impl Drop for Probe {
    fn drop(&mut self) {
        EVENTS.with_borrow_mut(|events| events.push((LastRef(self.0), states())));
    }
}

fn wait(mut f: Pin<&mut impl Future<Output = u32>>, id: usize) {
    let waker = Waker::from(Arc::new(Probe(id)));
    assert_eq!(
        f.as_mut().poll(&mut Context::from_waker(&waker)),
        Poll::Pending
    );
}

fn main() {
    let (send, receiver) = channel();
    let send = Rc::new(send);
    SENDERS.set(vec![send.clone()]);
    let mut one = Box::pin(controlled::controlled(receiver));
    wait(one.as_mut(), 1);
    wait(one.as_mut(), 2);
    assert!(send.fire(7));
    assert_eq!(
        EVENTS.take(),
        [
            (LastRef(1), vec![Waiting]),
            (Notify(2), vec![Delivered]),
            (LastRef(2), vec![Delivered]),
        ]
    );
    drop(one);
    assert_eq!(states(), [Released]);

    for handoff in [false, true] {
        let (first, a) = channel();
        let (second, b) = channel();
        let first = Rc::new(first);
        SENDERS.set(vec![first.clone(), Rc::new(second)]);
        let mut pair = Box::pin(sequence::sequence(a, b));
        wait(pair.as_mut(), 3);
        if handoff {
            assert!(first.fire(11));
            wait(pair.as_mut(), 4);
            assert_eq!(states(), [Released, Waiting]);
            assert_eq!(
                EVENTS.take(),
                [
                    (Notify(3), vec![Delivered, Fresh]),
                    (LastRef(3), vec![Delivered, Fresh]),
                ]
            );
        }
        drop(pair);
        if handoff {
            assert_eq!(EVENTS.take(), [(LastRef(4), vec![Released, Released])]);
            assert_eq!(states(), [Released, Released]);
        } else {
            // The first receiver's waker dies before disposal of the untouched second one.
            assert_eq!(EVENTS.take(), [(LastRef(3), vec![Released, Fresh])]);
            assert_eq!(states(), [Released, UnpolledDrop]);
        }
    }
}
