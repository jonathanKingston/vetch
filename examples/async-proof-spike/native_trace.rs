//! Native Rust oracle for the bounded polling adapter. Build with
//! rustc --edition=2024 native_trace.rs and read the TSV on stdout.
//! To link the independently built host add --cfg vetch_async_external
//! and --extern vetch_async_host=PATH/TO/libvetch_async_host.rlib.
//!
//! Each row replays one prefix from a fresh pinned future. Events are
//! 0 = poll, 1 = signal, 2 = cancel. Only --controlled adds a receiver
//! that accepts a payload at signal time. Other fixtures ignore signals.
//! Phases are 0 fresh, 1 waiting, 2 complete, 3 cancelled, 4 signalled.
//! Pn enters poll with a fresh waker n. Wn records wake_by_ref, Vn records
//! a consuming wake, N and R are Pending and Ready, D is frame disposal.
//! A pending row is sampled before teardown. Teardown is checked separately.
//!
//! The primary run uses the unmodified fixture futures. frame_drops records
//! disposal of the adapter's owned frame, including cancellation before poll.
//! Child counters are absent (-) where the fixtures expose no such hook.
//! noawait has no child. For wake_once only, a second, instrumented future
//! measures its own child's lifetime. Its entire public trace must match.
//! For controlled, the counters measure suspension. The owned receiver
//! itself exists from construction and its disposal is checked separately.
#![forbid(unsafe_code)]

#[cfg(not(vetch_async_external))]
#[path = "async_host.rs"]
mod vetch_async_host;
mod controlled {
    #[cfg(not(vetch_async_external))]
    use super::vetch_async_host;
    include!("controlled.rs");
}

mod noawait;
mod pending;
mod ready;
mod suspended;
mod wake_once {
    include!("wake_once.rs");

    // The observer needs to construct the same private child independently.
    // Keep the fixture itself unchanged and share its real poll implementation.
    pub(super) fn fresh(value: u32) -> WakeOnce {
        WakeOnce {
            polled: false,
            value,
        }
    }
}

use std::{
    cell::Cell,
    future::Future,
    io::{self, Write},
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll, Wake, Waker},
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Log {
    trace: Vec<String>,
    wake_by_ref: usize,
    wake: usize,
    frame_drops: usize,
}

type Shared = Arc<Mutex<Log>>;

struct PollWaker {
    id: usize,
    log: Shared,
}

impl Wake for PollWaker {
    fn wake_by_ref(self: &Arc<Self>) {
        let mut log = self.log.lock().unwrap();
        log.wake_by_ref += 1;
        log.trace.push(format!("W{}", self.id));
    }

    fn wake(self: Arc<Self>) {
        let mut log = self.log.lock().unwrap();
        log.wake += 1;
        log.trace.push(format!("V{}", self.id));
    }
}

struct Disposal(Shared);

impl Drop for Disposal {
    fn drop(&mut self) {
        let mut log = self.0.lock().unwrap();
        log.frame_drops += 1;
        log.trace.push("D".into());
    }
}

// Rust drops struct fields in declaration order. D is recorded *after*
// destroying the actual future, even if it was never polled.
struct Frame<F> {
    task: Pin<Box<F>>,
    _disposal: Disposal,
}

#[derive(Default)]
struct ChildCounts {
    starts: Cell<usize>,
    drops: Cell<usize>,
}

struct ObservedChild<'a> {
    inner: wake_once::WakeOnce,
    counts: &'a ChildCounts,
}

impl Future for ObservedChild<'_> {
    type Output = u32;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        Pin::new(&mut self.inner).poll(cx)
    }
}

impl Drop for ObservedChild<'_> {
    fn drop(&mut self) {
        self.counts.drops.set(self.counts.drops.get() + 1);
    }
}

async fn observed_wake_once(value: u32, counts: &ChildCounts) -> u32 {
    counts.starts.set(counts.starts.get() + 1);
    let child = ObservedChild {
        inner: wake_once::fresh(value),
        counts,
    };
    let output = child.await;
    assert_eq!(counts.drops.get(), 1, "completed child outlived await");
    output.wrapping_add(1)
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Snapshot {
    phase: u8,
    polls: usize,
    completions: usize,
    result: Option<u32>,
    children: Option<(usize, usize)>,
    log: Log,
}

#[derive(Clone, Copy)]
enum Observer<'a> {
    Plain,
    Child(&'a ChildCounts),
    Channel(&'a vetch_async_host::Sender, u32),
}

fn replay<F: Future>(
    future: F,
    events: &[u8],
    result: impl Fn(F::Output) -> u32,
    observer: Observer<'_>,
) -> Snapshot {
    let log = Shared::default();
    let mut frame = Some(Frame {
        task: Box::pin(future),
        _disposal: Disposal(log.clone()),
    });
    let mut snapshot = Snapshot::default();
    for &event in events {
        if event == b'1' {
            // Try delivery even after cancellation or completion. A successful
            // signal must wake exactly the latest waker without polling here.
            if let Observer::Channel(sender, payload) = observer {
                let start = log.lock().unwrap().trace.len();
                let fired = sender.fire(payload);
                assert_eq!(fired, snapshot.phase == 1);
                // Release the log before assertions. A failed check unwinds
                // through the frame destructor, which records its own event.
                let effects = log.lock().unwrap().trace[start..].to_vec();
                if fired {
                    assert_eq!(effects, [format!("W{}", snapshot.polls)]);
                    snapshot.phase = 4;
                } else {
                    assert!(effects.is_empty());
                }
            }
            continue;
        }
        let Some(active) = frame.as_mut() else {
            continue;
        };
        match event {
            b'0' => {
                snapshot.polls += 1;
                let id = snapshot.polls;
                let waker = Waker::from(Arc::new(PollWaker {
                    id,
                    log: log.clone(),
                }));
                let mut cx = Context::from_waker(&waker);
                log.lock().unwrap().trace.push(format!("P{id}"));
                // No mutex is held while the future can invoke its waker or drop.
                match active.task.as_mut().poll(&mut cx) {
                    Poll::Pending => {
                        // The frame and adapter each own a log reference.
                        // Only the receiver retains one additional waker.
                        drop(waker);
                        let held = usize::from(matches!(observer, Observer::Channel(..)));
                        assert_eq!(Arc::strong_count(&log), 2 + held);
                        log.lock().unwrap().trace.push("N".into());
                        snapshot.phase = 1;
                    }
                    Poll::Ready(value) => {
                        log.lock().unwrap().trace.push("R".into());
                        snapshot.phase = 2;
                        snapshot.completions += 1;
                        snapshot.result = Some(result(value));
                        drop(frame.take());
                    }
                }
            }
            b'2' => {
                drop(frame.take());
                snapshot.phase = 3;
            }
            _ => unreachable!(),
        }
    }
    snapshot.log = log.lock().unwrap().clone();
    snapshot.children = match observer {
        Observer::Plain => None,
        Observer::Child(c) => Some((c.starts.get(), c.drops.get())),
        Observer::Channel(sender, _) => {
            let life = sender.lifecycle();
            assert_eq!(life.registered, snapshot.phase == 1);
            assert_eq!(life.has_payload, snapshot.phase == 4);
            assert_eq!(life.receiver_drops, usize::from(frame.is_none()));
            assert_eq!(life.suspension_starts, usize::from(snapshot.polls > 0));
            assert_eq!(
                life.suspension_drops,
                life.suspension_starts * life.receiver_drops
            );
            Some((life.suspension_starts, life.suspension_drops))
        }
    };
    drop(frame);
    assert_eq!(log.lock().unwrap().frame_drops, 1);
    // Every poll waker holds its own reference to this log, including any
    // waker a child cloned. No registration may survive task disposal.
    assert_eq!(Arc::strong_count(&log), 1, "poll waker escaped teardown");
    match observer {
        Observer::Plain => {}
        Observer::Child(c) => assert_eq!(c.starts.get(), c.drops.get()),
        Observer::Channel(sender, payload) => {
            let life = sender.lifecycle();
            assert_eq!(life.receiver_drops, 1);
            assert_eq!(life.suspension_starts, life.suspension_drops);
            assert!(!life.registered && !life.has_payload && !sender.fire(payload));
        }
    }
    snapshot
}

fn observe(kind: &str, x: u32, events: &[u8]) -> Snapshot {
    let identity = |v| v;
    let mut s = match kind {
        "noawait" => replay(noawait::add(x), events, identity, Observer::Plain),
        "ready" => replay(ready::awaiting(x), events, identity, Observer::Plain),
        "pending" => replay(pending::with_pending(x), events, identity, Observer::Plain),
        "suspended" => replay(
            suspended::suspended(),
            events,
            |()| unreachable!(),
            Observer::Plain,
        ),
        "wake_once" => replay(wake_once::with_wake(x), events, identity, Observer::Plain),
        "controlled" => {
            let (sender, receiver) = vetch_async_host::channel();
            replay(
                controlled::controlled(receiver),
                events,
                identity,
                Observer::Channel(&sender, x),
            )
        }
        _ => unreachable!(),
    };
    if kind == "noawait" {
        s.children = Some((0, 0));
    } else if kind == "wake_once" {
        let counts = ChildCounts::default();
        let mut mirror = replay(
            observed_wake_once(x, &counts),
            events,
            identity,
            Observer::Child(&counts),
        );
        let children = mirror.children.take();
        assert_eq!(s, mirror, "instrumentation changed observable behavior");
        s.children = children;
    }
    let done = s.phase == 2;
    let disposed = matches!(s.phase, 2 | 3);
    assert_eq!(s.result, done.then(|| ready::sync_add(x)));
    assert_eq!(s.completions, usize::from(done));
    assert_eq!(s.log.frame_drops, usize::from(disposed));
    assert_eq!(s.log.wake, 0);
    let woke = kind == "wake_once" && s.polls > 0;
    if kind == "controlled" {
        assert!(s.log.wake_by_ref <= 1);
    } else {
        assert_eq!(s.log.wake_by_ref, usize::from(woke));
    }
    if woke {
        assert_eq!(s.log.trace[0..3], ["P1", "W1", "N"]);
    }
    if kind == "wake_once" {
        assert_eq!(s.children, Some((woke.into(), (woke && disposed).into())));
    }
    s
}

// Each TSV row uses one payload. Also deliver distinct values to simultaneous
// tasks and check that a duplicate signal cannot overwrite the first value.
fn check_signal_isolation() {
    let (a, rx) = vetch_async_host::channel();
    let (b, ry) = vetch_async_host::channel();
    let mut first = std::pin::pin!(controlled::controlled(rx));
    let mut second = std::pin::pin!(controlled::controlled(ry));
    let mut cx = Context::from_waker(Waker::noop());
    assert!(!a.fire(123));
    assert!(first.as_mut().poll(&mut cx).is_pending());
    assert!(second.as_mut().poll(&mut cx).is_pending());
    assert!(a.fire(u32::MAX));
    assert!(!a.fire(8));
    assert!(b.fire(6));
    assert_eq!(second.as_mut().poll(&mut cx), Poll::Ready(7));
    assert!(a.lifecycle().has_payload);
    assert_eq!(first.as_mut().poll(&mut cx), Poll::Ready(0));
    // Both outer futures still exist, but their awaited receivers are gone.
    assert_eq!(a.lifecycle().receiver_drops, 1);
    assert_eq!(b.lifecycle().receiver_drops, 1);
}

fn main() -> io::Result<()> {
    let mut kinds = vec!["noawait", "ready", "pending", "suspended", "wake_once"];
    match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => {}
        [flag] if flag == "--controlled" => {
            check_signal_isolation();
            kinds.push("controlled");
        }
        _ => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected [--controlled]",
            ));
        }
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "kind\tinput\tevents\tphase\tpolls\twake_by_ref\twake\tcompletions\tframe_drops\tchild_starts\tchild_drops\tresult\ttrace"
    )?;
    for kind in kinds {
        for input in [0, 1, u32::MAX - 1, u32::MAX] {
            for len in 0..=7 {
                let mut digits = vec![b'0'; len];
                for mut code in 0..3_usize.pow(len as u32) {
                    for digit in digits.iter_mut().rev() {
                        *digit = b'0' + (code % 3) as u8;
                        code /= 3;
                    }
                    let s = observe(kind, input, &digits);
                    let events = if len == 0 {
                        "-"
                    } else {
                        str::from_utf8(&digits).unwrap()
                    };
                    let (starts, drops) = s.children.map_or(("-".into(), "-".into()), |(a, b)| {
                        (a.to_string(), b.to_string())
                    });
                    let result = s.result.map_or_else(|| "-".into(), |x| x.to_string());
                    let trace = if s.log.trace.is_empty() {
                        "-".into()
                    } else {
                        s.log.trace.join(",")
                    };
                    writeln!(
                        out,
                        "{kind}\t{input}\t{events}\t{}\t{}\t{}\t{}\t{}\t{}\t{starts}\t{drops}\t{result}\t{trace}",
                        s.phase,
                        s.polls,
                        s.log.wake_by_ref,
                        s.log.wake,
                        s.completions,
                        s.log.frame_drops
                    )?;
                }
            }
        }
    }
    out.flush()
}
