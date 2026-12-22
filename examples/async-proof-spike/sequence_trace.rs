//! Replay every four-event history up to length seven on the actual Rust
//! future. Each row is sampled before destroying any still-live frame.
//! Events 0,1,2,3 mean poll, first signal, cancel, second signal.
//! Trace tokens Pn/Rn are Pending/Ready from poll n and Wn is wake_by_ref
//! on poll n's waker. C drops a live frame and - denotes an ignored event.
#![forbid(unsafe_code)]

#[cfg(not(vetch_async_external))]
#[path = "async_host.rs"]
mod vetch_async_host;
mod sequence {
    #[cfg(not(vetch_async_external))]
    use super::vetch_async_host;
    include!("sequence.rs");
}

use std::{
    cell::Cell,
    future::Future,
    io::{self, Write},
    sync::{
        Arc, Weak,
        atomic::{AtomicUsize, Ordering::SeqCst},
    },
    task::{Context, Poll, Wake, Waker},
};
use vetch_async_host::{Lifecycle, Sender, channel};

struct Stamp {
    poll: usize,
    notified: Arc<AtomicUsize>,
}

impl Wake for Stamp {
    fn wake(self: Arc<Self>) {
        panic!("unexpected consuming wake");
    }

    fn wake_by_ref(self: &Arc<Self>) {
        assert_eq!(self.notified.swap(self.poll, SeqCst), 0, "extra wake");
    }
}

struct Disposal<'a> {
    frames: &'a Cell<usize>,
    senders: &'a [Sender; 2],
}

impl Drop for Disposal<'_> {
    fn drop(&mut self) {
        // Check here, before recording the parent drop. Looking only after
        // drop(frame) would also pass if the parent were released first.
        if !std::thread::panicking() {
            for sender in self.senders {
                let child = sender.lifecycle();
                assert_eq!(child.receiver_drops, 1, "receiver outlived its frame");
                assert!(!child.registered && !child.has_payload);
            }
        }
        self.frames.set(self.frames.get() + 1);
    }
}

// Infer the live phase from the actual channels. Dropping either receiver
// ends its suspension only if registration had started.
fn phase([a, b]: [Lifecycle; 2], closed: bool, ready: bool, polled: bool) -> u8 {
    assert_eq!(a.suspension_starts, usize::from(polled));
    assert_eq!(
        a.receiver_drops,
        usize::from(closed || b.suspension_starts == 1)
    );
    assert_eq!(b.receiver_drops, usize::from(closed));
    for child in [a, b] {
        assert!(child.suspension_starts <= 1);
        assert_eq!(
            child.suspension_drops,
            child.suspension_starts * child.receiver_drops
        );
        assert_eq!(
            usize::from(child.registered) + usize::from(child.has_payload),
            child.suspension_starts - child.suspension_drops
        );
    }
    if closed {
        return if ready { 2 } else { 3 };
    }
    match (a.registered, a.has_payload, b.registered, b.has_payload) {
        (false, false, false, false) if !polled => 0,
        (true, false, false, false) => 1,
        (false, true, false, false) => 4,
        (false, false, true, false) => 5,
        (false, false, false, true) => 6,
        _ => panic!("invalid channel state"),
    }
}

fn replay(out: &mut impl Write, inputs: [u32; 2], events: &[u8]) -> io::Result<()> {
    let (first, a) = channel();
    let (second, b) = channel();
    let senders = [first, second];
    let drops = Cell::new(0);
    // Tuple fields drop in declaration order. Record disposal after the
    // future and its captures have actually gone out of scope.
    let parent = Disposal {
        frames: &drops,
        senders: &senders,
    };
    let mut frame = Some((Box::pin(sequence::sequence(a, b)), parent));
    let mut latest = Weak::new();
    let notified = Arc::new(AtomicUsize::new(0));
    let mut polls = 0;
    let mut result = None;
    let mut trace = Vec::new();
    let mut state = 0;
    for &event in events {
        let mut wake = 0;
        let token = match event {
            b'0' if frame.is_some() => {
                polls += 1;
                let stamp = Arc::new(Stamp {
                    poll: polls,
                    notified: notified.clone(),
                });
                latest = Arc::downgrade(&stamp);
                let waker = Waker::from(stamp);
                let task = &mut frame.as_mut().unwrap().0;
                match task.as_mut().poll(&mut Context::from_waker(&waker)) {
                    Poll::Pending => format!("P{polls}"),
                    Poll::Ready(value) => {
                        assert_eq!(
                            senders.each_ref().map(|s| s.lifecycle().receiver_drops),
                            [1, 1]
                        );
                        result = Some(value);
                        drop(frame.take());
                        format!("R{polls}")
                    }
                }
            }
            b'1' | b'3' => {
                let index = usize::from(event == b'3');
                let sender = &senders[index];
                let registered = sender.lifecycle().registered;
                // Wrong, early and duplicate signals must not overwrite a value.
                let value = if registered {
                    inputs[index]
                } else {
                    !inputs[index]
                };
                let accepted = sender.fire(value);
                assert_eq!(accepted, registered);
                if accepted {
                    wake = polls;
                    format!("W{polls}")
                } else {
                    "-".into()
                }
            }
            b'2' if frame.is_some() => {
                drop(frame.take());
                "C".into()
            }
            b'0' | b'2' => "-".into(),
            _ => unreachable!(),
        };
        assert_eq!(notified.swap(0, SeqCst), wake, "wrong waker");
        trace.push(token);
        let life = senders.each_ref().map(|s| s.lifecycle());
        state = phase(life, frame.is_none(), result.is_some(), polls > 0);
        let held = life.iter().filter(|s| s.registered).count();
        // Clones of the same Waker share one Stamp and therefore just
        // one reference to notified. Check both the owner and its clones.
        assert_eq!(latest.strong_count(), held, "wrong waker retained");
        assert_eq!(Arc::strong_count(&notified), 1 + held, "waker escaped");
        assert_eq!(drops.get(), usize::from(frame.is_none()));
    }

    let [a, b] = senders.each_ref().map(|s| s.lifecycle());
    let events = if events.is_empty() {
        "-"
    } else {
        str::from_utf8(events).unwrap()
    };
    let trace = if trace.is_empty() {
        "-".into()
    } else {
        trace.join(",")
    };
    let result = result.map_or_else(|| "-".into(), |v| v.to_string());
    writeln!(
        out,
        "{}\t{}\t{events}\t{state}\t{polls}\t{}\t{}\t{}\t{}\t{result}\t{trace}",
        inputs[0],
        inputs[1],
        drops.get(),
        a.suspension_starts + b.suspension_starts,
        a.suspension_drops + b.suspension_drops,
        a.receiver_drops + b.receiver_drops
    )?;

    drop(frame);
    assert_eq!(drops.get(), 1);
    for sender in senders {
        assert!(!sender.fire(13));
        let life = sender.lifecycle();
        assert_eq!(life.receiver_drops, 1);
        assert_eq!(life.suspension_drops, life.suspension_starts);
        assert!(!life.registered && !life.has_payload);
    }
    assert_eq!(latest.strong_count(), 0);
    assert_eq!(Arc::strong_count(&notified), 1);
    assert_eq!(notified.load(SeqCst), 0);
    Ok(())
}

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "first\tsecond\tevents\tphase\tpolls\tframe_drops\tsuspension_starts\tsuspension_drops\treceiver_drops\tresult\ttrace"
    )?;
    for pair in [
        [0, 1],
        [u32::MAX, 1],
        [1, u32::MAX - 1],
        [0x8000_0001, 0x8000_0002],
    ] {
        for length in 0..=7 {
            let mut history = vec![b'0'; length];
            for mut index in 0..4usize.pow(length as u32) {
                for digit in history.iter_mut().rev() {
                    *digit = b'0' + (index % 4) as u8;
                    index /= 4;
                }
                replay(&mut out, pair, &history)?;
            }
        }
    }
    out.flush()
}
