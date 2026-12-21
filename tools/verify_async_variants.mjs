// Native Rust differential checks for renamed and multi-export async fixtures.
// Compile each crate once. Every prebuilt emitter sees the same extracted LLBC.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { createSequence, createTask } from "../examples/async-proof-spike/driver.mjs";
import { requireLeanRejection } from "./lean_rejection.mjs";

const [bundle, lower, ...emitters] = process.argv.slice(2).map((p) => resolve(p));
if (!emitters.length) {
  throw Error("usage: node tools/verify_async_variants.mjs AENEAS_BUNDLE ASYNC_LOWER LLBC_EMIT_JS...");
}

const bodies = {
  plain: "v",
  ring: "v.wrapping_sub(0xffffffff).wrapping_mul(0x80000003)",
  wrap: "v.wrapping_mul(0xfffffff1u32).wrapping_add(37).wrapping_sub(10)",
  // A value name can coexist with the standard module path.
  std: "std::future::ready(v).await",
  pre: "core::future::ready(v.wrapping_mul(0xfffffff1)).await.wrapping_sub(99)",
  post: "std::future::ready(v).await.wrapping_mul(1_000_003u32).wrapping_add(3_543_922_371)",
  nested: "(std::future::ready(v.wrapping_add(0x10)).await).wrapping_mul(0b10101)",
  both: "let v = core::future::ready(v.wrapping_sub(1).wrapping_add(0o377u32)).await; "
    + "v.wrapping_mul(1743).wrapping_sub(39)",
};
const awaitAfter = { std: 0, pre: 1, post: 0, nested: 1, both: 2 };
const immediate = Object.entries(bodies)
  .map(([n, body]) => `pub async fn ${n}(v: u32) -> u32 { ${body} }\n`).join("")
  + "pub fn sync_check(v: u32) -> u32 { v.wrapping_sub(0x55) }\n";

// Keep a unary task next to a noncommutative two-receiver continuation.
// The bindings shadow the owned receivers only after each await completes.
const receivers = `use vetch_async_host::Receiver;
pub async fn offset(ch: Receiver) -> u32 {
    let reply = ch.await;
    reply.wrapping_sub(33)
}
pub async fn delta(first: Receiver, second: Receiver) -> u32 {
    let first = first.await;
    let second = second.await;
    first.wrapping_sub(second)
}
`;

// The child shadows its input only after the field initializer runs.
// Keep the same ready sibling in both crates. Its local binds a u32,
// independently of the child constructor in the other function.
function suspended(name, type, action, continuation) {
  return `use std::{future::Future, pin::Pin, task::{Context, Poll},};
pub struct ${type} { started: bool, payload: u32 }
impl Future for ${type} {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, _ctx: &mut Context<'_>) -> Poll<u32> {
        if self.started { return Poll::Ready(self.payload); }
        self.started = true;
        ${action}
        Poll::Pending
    }
}
pub async fn ${name}(input: u32) -> u32 {
    let input = ${type} { started: false, payload: input };
    input.await.${continuation}
}
pub async fn both(v: u32) -> u32 { ${bodies.both} }
`;
}

// The actual Rust poll and waker determine every expected value, poll count
// and wake. Check the lowered Rust separately before running the JS backend.
function oracle(names, sync, mixed) {
  return `#![forbid(unsafe_code)]
mod original;
mod lowered;
use std::{future::Future, pin::pin, sync::{Arc, atomic::{AtomicBool, Ordering}}, task::{Context, Poll, Wake, Waker}};

#[derive(Default)]
struct Probe(AtomicBool);
impl Wake for Probe {
    fn wake(self: Arc<Self>) { panic!("unexpected owned wake"); }
    fn wake_by_ref(self: &Arc<Self>) { assert!(!self.0.swap(true, Ordering::Relaxed)); }
}

fn check(name: &str, task: impl Future<Output=u32>, x: u32, value: u32,
         step: fn(u32, u32) -> u32, wake: fn(u32, u32) -> bool,
         register: fn(u32, u32) -> bool, signals: &[&dyn Fn()]) {
    let mut task = pin!(task);
    let mut phase = 0;
    let mut wakes = 0;
    for turn in 0..3 {
        let probe = Arc::new(Probe::default());
        let waker = Waker::from(probe.clone());
        let actual = task.as_mut().poll(&mut Context::from_waker(&waker));
        drop(waker);
        assert_eq!(register(phase, 0), Arc::strong_count(&probe) == 2);
        assert_eq!(wake(phase, 0), probe.0.load(Ordering::Relaxed));
        phase = step(phase, 0);
        if let Some(fire) = signals.get(turn) {
            assert!(actual.is_pending() && !probe.0.load(Ordering::Relaxed));
            fire();
            let event = [1, 3][turn]; // First or second receiver.
            assert_eq!(wake(phase, event), probe.0.load(Ordering::Relaxed));
            phase = step(phase, event);
        }
        assert_eq!(Arc::strong_count(&probe), 1);
        let woke = probe.0.load(Ordering::Relaxed);
        wakes |= u32::from(woke) << turn;
        if let Poll::Ready(result) = actual {
            assert_eq!(phase, 2);
            assert_eq!(value, result, "{name}({x})");
            println!("{name} {x} {result} {} {wakes}", turn + 1);
            return;
        }
        assert_eq!(phase, if signals.is_empty() { 1 } else { [4, 6][turn] });
    }
    panic!("{name} did not complete")
}

fn main() {
    let edges = [0, 1, u32::MAX, u32::MAX - 1, 0x80000000, 0x7fffffff, 65535, 0xaaaa5555];
    let mut state = 0xaaaa5555u32;
    let more = (0..2048).map(|_| {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        state
    });
    for x in edges.into_iter().chain(more) {
${sync ? "        assert_eq!(original::sync_check(x), lowered::sync_check(x));" : ""}
${mixed ? `        let (tx, ch) = vetch_async_host::channel();
        check("offset", original::offset(ch), x, lowered::offset(x), lowered::offset_step,
              lowered::offset_wake, lowered::offset_register, &[&|| assert!(tx.fire(x))]);
        let (ta, a) = vetch_async_host::channel();
        let (tb, b) = vetch_async_host::channel();
        check("delta", original::delta(a, b), x, lowered::delta(x, !x), lowered::delta_step,
              lowered::delta_wake, lowered::delta_register, &[&|| assert!(ta.fire(x)), &|| assert!(tb.fire(!x))]);`
: names.map((n) => `        check("${n}", original::${n}(x), x, lowered::${n}(x), lowered::${n}_step, lowered::${n}_wake, |_, _| false, &[]);`).join("\n")}
    }
}
`;
}

function compare(module, [name, input, expected, polls, wakes, kind]) {
  const pair = kind === "sequence", single = kind === "controlled";
  const task = pair ? createSequence(module, name) : createTask(module, name, single ? undefined : input);
  assert.equal(task.phase, 0);
  let observed = 0;
  for (let i = 0; i < polls; i++) {
    if (!pair && !single) assert.equal(task.signal(), false);
    const reply = task.poll({ wakeByRef() { observed += 1 << i; } });
    if ((pair || single) && !reply.ready) {
      assert.equal(observed, (1 << i) - 1, "receiver woke before delivery");
      if (pair) assert(task.signal(i, i === 0 ? input : ~input >>> 0));
      else assert(task.signal(input));
    }
    assert.equal(observed, wakes & ((1 << (i + 1)) - 1), "native wake mismatch");
    assert.equal(reply.ready, i === polls - 1);
    if (reply.ready) assert.equal(reply.value, expected, `native result mismatch for ${name}(${input})`);
  }
  assert.equal(task.phase, 2);
  assert.equal(task.lifecycle.frameDrops, 1);
  if (pair) assert.equal(task.lifecycle.receiverDrops, 2);
  assert.equal(task.lifecycle.suspensionStarts, polls - 1);
  assert.equal(task.lifecycle.suspensionDrops, polls - 1);
}

const charon = join(bundle, "charon");
const toolchain = execFileSync(charon, ["toolchain-version"], { encoding: "utf8", timeout: 10000 }).trim();
async function verify(source, kinds) {
  const names = Object.keys(kinds);
  const sync = source === immediate;
  const mixed = source === receivers;
  const cwd = mkdtempSync(join(tmpdir(), "vetch-async-variants-"));
  const options = { cwd, env: { ...process.env, RUSTUP_TOOLCHAIN: toolchain }, encoding: "utf8", timeout: 60000 };
  const run = (program, ...args) => execFileSync(program, args, options);
  try {
    writeFileSync(join(cwd, "original.rs"), source);
    run(lower, "original.rs", "lowered.rs", "plan.json");
    const plan = JSON.parse(readFileSync(join(cwd, "plan.json"), "utf8"));
    assert.equal(plan.source_sha256, createHash("sha256").update(source).digest("hex"));
    assert.deepEqual(plan.tasks.map((t) => [t.name, t.kind]), Object.entries(kinds));
    assert.deepEqual(plan.synchronous, sync ? ["sync_check"] : []);
    assert.deepEqual(plan.synchronous_ops, sync ? { sync_check: [{ op: "wrapping_sub", operand: 85 }] } : {});
    for (const task of plan.tasks) {
      assert.equal(task.await_after, awaitAfter[task.name], task.name);
      assert.equal(task.await_binding, { both: "v", offset: "reply" }[task.name], task.name);
    }

    const fixture = (file) => new URL(`../examples/async-proof-spike/${file}`, import.meta.url);
    const host = mixed ? ["--extern", "vetch_async_host=libvetch_async_host.rlib"] : [];
    if (mixed) {
      assert.equal(plan.tasks[1].combine, "wrapping_sub");
      run("rustc", "--edition=2024", "--crate-name=vetch_async_host", "--crate-type=lib",
        fileURLToPath(fixture("async_host.rs")));
    }
    writeFileSync(join(cwd, "oracle.rs"), oracle(names, sync, mixed));
    run("rustc", "--edition=2024", "-Dwarnings", ...host, "oracle.rs", "-o", "oracle");
    const samples = run(join(cwd, "oracle")).trimEnd().split("\n").map((line, i) => {
      const [name, ...values] = line.split(" ");
      assert.equal(name, names[i % names.length]);
      assert.equal(values.length, 4);
      const [x, value, polls, wakes] = values.map(Number);
      const kind = kinds[name];
      const eager = kind === "ready" || kind === "noawait";
      assert.equal(polls, eager ? 1 : kind === "sequence" ? 3 : 2);
      assert.equal(wakes, mixed ? (1 << (polls - 1)) - 1 : Number(kind === "wake_once"));
      return [name, x, value, polls, wakes, kind];
    });
    assert.equal(samples.length, names.length * 2056);
    run(charon, "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
      "--dest-file=lowered.llbc", "--", "--crate-type=lib", "--edition=2024", "lowered.rs");
    assert.equal(JSON.parse(readFileSync(join(cwd, "lowered.llbc"), "utf8")).has_errors, false);
    writeFileSync(join(cwd, "bindings.json"), "{}");
    for (const [i, emitter] of emitters.entries()) {
      const output = join(cwd, `variant-${i}.mjs`);
      run(emitter, "lowered.llbc", output, "bindings.json");
      const module = await import(pathToFileURL(output));
      for (const sample of samples) {
        compare(module, sample);
        const [name, x] = sample;
        if (name === "plain") assert.equal(module.sync_check(x), (x - 85) >>> 0);
      }
      if (sync) {
        // Two valid functions with the same signature are not interchangeable.
        const witness = samples.find(([name, x]) => name === "pre" && x === 0xffff_ffff);
        assert.throws(() => compare({ ...module, pre: module.post }, witness), /native result mismatch/);
      } else if (mixed) {
        const reversed = { ...module, delta: (a, b) => module.delta(b, a) };
        const witness = samples.find(([name, x]) => name === "delta" && x === 0);
        assert.throws(() => compare(reversed, witness), /native result mismatch/);
      } else if (kinds.after_wake) {
        const silent = { ...module, after_wake_wake: () => false };
        assert.throws(() => compare(silent, samples[0]), /native wake mismatch/);
      }
    }
    function reject(label, changed, diagnostic, ...flags) {
      assert.notEqual(source, changed);
      writeFileSync(join(cwd, "changed.rs"), changed);
      run("rustc", "--edition=2024", "-Funsafe-code", "-Dwarnings", "--crate-type=lib",
        "--emit=metadata", ...flags, "changed.rs");
      const refused = spawnSync(lower, ["changed.rs", "invalid.rs", "invalid.json"], options);
      requireLeanRejection(refused, label, diagnostic);
      assert(!existsSync(join(cwd, "invalid.rs")) && !existsSync(join(cwd, "invalid.json")));
    }
    if (sync) {
      // This still compiles because the old v remains in scope. Ignoring
      // the attribute would incorrectly run the disabled await.
      reject("disabled await", source.replace("let v =", "#[cfg(any())] let v ="),
        "expected a single immutable binding of an await result");
    } else if (mixed) {
      // A later local module wins over the external crate even with the exact import.
      const shadow = readFileSync(fixture("controlled.rs"), "utf8")
        + "mod vetch_async_host { pub type Receiver = std::future::Ready<u32>; }";
      reject("local receiver", shadow, "async frontend requires closed function items", ...host);
    } else {
      const diagnostic = "unsupported Future declaration or poll body";
      reject("reordered fields", source.replace("started: bool, payload: u32", "payload: u32, started: bool"), diagnostic);
      if (kinds.after_wake) {
        const silent = source.replace("_ctx.waker()", "#[cfg(any())] _ctx.waker()");
        reject("disabled wake", silent, diagnostic);
      }
    }
    return samples.length;
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}

const kinds = Object.fromEntries(Object.keys(bodies).map((n) => [n, n in awaitAfter ? "ready" : "noawait"]));
let count = await verify(immediate, kinds);
count += await verify(suspended("after_pause", "Pause", "let _ = _ctx;", "wrapping_sub(9)"),
  { after_pause: "pending_once", both: "ready" });
count += await verify(suspended("after_wake", "Nudge", "_ctx.waker().wake_by_ref();", "wrapping_mul(3).wrapping_add(7)"),
  { after_wake: "wake_once", both: "ready" });
count += await verify(receivers, { offset: "controlled", delta: "sequence" });
const profiles = emitters.length === 1 ? "one emitter" : `${emitters.length} emitters`;
console.log(`Matched ${count} native async cases on ${profiles}.`);
