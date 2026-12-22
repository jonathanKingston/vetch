// Run directly with a directory of shared kernel modules and a native TSV
// trace file (stdin by default). --ready-only compares the first two
// fixtures while still checking the full native history inventory.
// --controlled includes the optional single-signal receiver fixture.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { createTask } from "./driver.mjs";

const args = process.argv.slice(2);
const modes = args.filter((arg) => arg.startsWith("--"));
const [mode] = modes;
const [directory, trace, ...extra] = args.filter((arg) => !arg.startsWith("--"));
const readyOnly = mode === "--ready-only";
const controlled = mode === "--controlled";
if (!directory || extra.length || modes.length > 1
    || (mode && !readyOnly && !controlled && mode !== "--smoke") || (mode === "--smoke" && trace)) {
  throw new Error("usage: node compare.mjs DIRECTORY [TRACE.tsv] [--smoke | --ready-only | --controlled]");
}

const immediate = { noawait: "add", ready: "awaiting" };
const inputs = [0, 1, 0xffff_fffe, 0xffff_ffff];
const silent = { wakeByRef() { assert.fail("Unexpected wake"); } };
const kernels = new Map();

async function load(kind) {
  const module = await import(pathToFileURL(join(directory, `${kind}.mjs`)));
  kernels.set(kind, module);
  return module;
}

function smoke(kernel, name) {
  for (const input of inputs) {
    let evaluated = 0;
    const observed = {
      ...kernel,
      [name](arg) {
        assert.equal(this, undefined);
        evaluated++;
        return kernel[name](arg);
      },
    };
    const task = createTask(observed, name, input);
    assert.equal(task.phase, 0);
    assert.equal(task.signal(), false);
    assert.equal(evaluated, 0);
    assert.deepEqual(task.poll(silent), { ready: true, value: (input + 1) >>> 0 });
    assert.equal(evaluated, 1);
    assert.equal(task.phase, 2);
    assert.equal(task.cancel(), false);
    assert.throws(() => task.poll(silent), /terminal/);
    const cancelled = createTask(observed, name, input);
    assert.equal(cancelled.cancel(), true);
    assert.equal(cancelled.cancel(), false);
    assert.equal(cancelled.phase, 3);
    assert.equal(cancelled.lifecycle.frameDrops, 1);
    assert.throws(() => cancelled.poll(silent), /terminal/);
    assert.equal(evaluated, 1);
  }
  for (const invalid of [-1, 2 ** 32, 0.5, NaN, null, undefined, "1", 1n]) {
    assert.throws(() => createTask(kernel, name, invalid), RangeError);
  }
}

for (const [kind, name] of Object.entries(immediate)) smoke(await load(kind), name);
console.log("Immediate Rust task smoke checks passed.");

function checkSuspension(kernel) {
  let evaluations = 0;
  const observed = {
    ...kernel,
    with_wake(arg) {
      assert.deepEqual(task.lifecycle, { frameDrops: 0, suspensionStarts: 1, suspensionDrops: 1 });
      evaluations++;
      return kernel.with_wake(arg);
    },
  };
  const task = createTask(observed, "with_wake", 0xffff_ffff);
  const other = createTask(kernel, "with_wake", 41);
  assert(Object.isFrozen(task));
  let wakes = 0, otherWakes = 0;
  const waker = {
    wakeByRef() {
      assert.equal(this, waker);
      wakes++;
      assert.equal(task.phase, 1);
      assert.deepEqual(task.lifecycle, { frameDrops: 0, suspensionStarts: 1, suspensionDrops: 0 });
      assert.throws(() => task.poll(silent), /Reentrant/);
      assert.throws(() => task.signal(), /Reentrant/);
      assert.throws(() => task.cancel(), /Reentrant/);
      // A different owner of the same kernel can be polled inside a wake.
      assert.deepEqual(other.poll({ wakeByRef() {
        otherWakes++;
        assert.throws(() => task.cancel(), /Reentrant/);
      } }), { ready: false });
    },
  };
  assert.deepEqual(task.poll(waker), { ready: false });
  assert.equal(wakes, 1);
  assert.equal(otherWakes, 1);
  assert.deepEqual(other.poll(silent), { ready: true, value: 42 });
  assert.equal(task.phase, 1);
  assert.equal(evaluations, 0);
  assert.equal(task.signal(), false);
  assert.equal(wakes, 1);
  assert.deepEqual(task.poll(silent), { ready: true, value: 0 });
  assert.equal(evaluations, 1);
  assert.throws(() => task.poll(silent), /terminal/);
  assert.equal(task.signal(), false);
  assert.equal(task.cancel(), false);

  const failing = createTask(observed, "with_wake", 7);
  assert.throws(() => failing.poll({ wakeByRef() { throw new Error("bad waker"); } }), /bad waker/);
  assert.equal(failing.phase, 3);
  assert.equal(failing.cancel(), false);
  assert.throws(() => failing.poll(silent), /terminal/);
  assert.deepEqual(failing.lifecycle, { frameDrops: 1, suspensionStarts: 1, suspensionDrops: 1 });
  assert.equal(evaluations, 1);

  const invalid = createTask(kernel, "with_wake", 0);
  assert.throws(() => invalid.poll({}), /wakeByRef/);
  assert.equal(invalid.lifecycle.frameDrops, 1);
  assert.throws(() => createTask({}, "with_wake", 0), /Missing kernel/);

  // Even reading the callback can reenter the adapter.
  const recursive = createTask(kernel, "with_wake", 0);
  assert.throws(() => recursive.poll({ get wakeByRef() { return recursive.cancel(); } }), /Reentrant/);
  assert.equal(recursive.phase, 3);
  assert.equal(recursive.lifecycle.frameDrops, 1);

  // Self-waking by reference grants no registration for a later signal.
  const unsolicited = createTask({ ...kernel, with_wake_wake: () => true }, "with_wake", 0);
  let notifications = 0;
  unsolicited.poll({ wakeByRef() { notifications++; } });
  assert.throws(() => unsolicited.signal(), /Invalid signal transition/);
  assert.equal(notifications, 1);
  assert.equal(unsolicited.phase, 3);
  assert.equal(unsolicited.lifecycle.suspensionDrops, 1);

  for (const [override, error] of [
    [{ with_wake_step: () => 8 }, /Invalid pending transition/],
    [{ with_wake_wake: () => 1 }, /Invalid kernel wake result/],
    [{ with_wake_step: () => 2 }, /Invalid ready transition/],
  ]) {
    const broken = createTask({ ...kernel, ...override }, "with_wake", 0);
    assert.throws(() => broken.poll(silent), error);
    assert.equal(broken.phase, 3);
    assert.equal(broken.lifecycle.frameDrops, 1);
    assert.equal(broken.cancel(), false);
  }
}

function checkControlled(kernel) {
  let wakes = 0, finishes = 0;
  const observed = {
    ...kernel,
    controlled(payload) { finishes++; return kernel.controlled(payload); },
  };
  assert.throws(() => createTask(kernel, "controlled", 1), /takes input at signal/);
  const task = createTask(observed, "controlled");
  const current = {
    wakeByRef() {
      assert.equal(this, current);
      assert.equal(task.phase, 4);
      assert.throws(() => task.poll(silent), /Reentrant/);
      assert.throws(() => task.signal(9), /Reentrant/);
      assert.throws(() => task.cancel(), /Reentrant/);
      wakes++;
    },
  };
  assert.equal(task.signal(6), false);
  assert.deepEqual(task.poll(silent), { ready: false });
  assert.deepEqual(task.poll(current), { ready: false });
  // Registration captures this particular callback and receiver.
  current.wakeByRef = silent.wakeByRef;
  for (const bad of [-1, 2 ** 32, 0.5, NaN, null, undefined, "1", 1n]) {
    assert.throws(() => task.signal(bad), RangeError);
    assert.equal(task.phase, 1);
  }
  assert.equal(task.signal(41), true);
  assert.equal(task.signal(99), false);
  assert.equal(wakes, 1);
  assert.equal(task.phase, 4);
  assert.equal(finishes, 0);
  assert.deepEqual(task.poll(silent), { ready: true, value: 42 });
  assert.equal(task.signal(10), false);
  assert.equal(finishes, 1);

  const abandoned = createTask(observed, "controlled");
  abandoned.poll(silent);
  assert.equal(abandoned.cancel(), true);
  assert.equal(abandoned.signal(55), false);

  const cancelled = createTask(observed, "controlled");
  cancelled.poll({ wakeByRef() {} });
  assert.equal(cancelled.signal(83), true);
  assert.equal(cancelled.cancel(), true);
  assert.equal(cancelled.signal(9), false);
  assert.equal(finishes, 1);

  const broken = createTask(observed, "controlled");
  broken.poll({ wakeByRef() { throw Error("bad registration"); } });
  assert.throws(() => broken.signal(12), /bad registration/);
  assert.equal(broken.signal(1), false);
  assert.deepEqual(broken.lifecycle, { frameDrops: 1, suspensionStarts: 1, suspensionDrops: 1 });
  const unregistered = createTask({ ...kernel, controlled_register: () => false }, "controlled");
  assert.throws(() => unregistered.poll(silent), /Invalid waker registration/);
  assert.equal(unregistered.lifecycle.frameDrops, 1);
}

function replay(kind, name, input, events) {
  const initial = kind === "suspended" || kind === "controlled" ? undefined : input;
  const task = createTask(kernels.get(kind), name, initial);
  const log = [];
  let polls = 0, refs = 0, wakes = 0, completions = 0, result = "-";
  for (const event of events) {
    if (event === "0") {
      const id = ++polls;
      log.push(`P${id}`);
      const reply = task.poll({
        wakeByRef() { refs++; log.push(`W${id}`); },
        wake() { wakes++; log.push(`V${id}`); },
      });
      log.push(reply.ready ? "R" : "N");
      if (reply.ready) {
        completions++;
        result = reply.value;
      }
    } else if (event === "1") {
      const delivering = kind === "controlled" && task.phase === 1;
      assert.equal(task.signal(input), delivering);
    } else {
      task.cancel();
    }
    if (task.phase === 2 || task.phase === 3) {
      log.push("D");
      break;
    }
  }
  // Only instrumented fixtures and the trivially childless task report these.
  const visible = kind === "noawait" || kind === "wake_once" || kind === "controlled";
  const { frameDrops, suspensionStarts, suspensionDrops } = task.lifecycle;
  const row = [
    kind, input, events || "-", task.phase, polls, refs, wakes, completions, frameDrops,
    visible ? suspensionStarts : "-", visible ? suspensionDrops : "-", result, log.join(",") || "-",
  ].join("\t");
  // The native oracle takes its snapshot before dropping a live future.
  task.cancel();
  const final = task.lifecycle;
  assert.equal(final.frameDrops, 1);
  assert.equal(final.suspensionDrops, final.suspensionStarts);
  return row;
}

if (mode !== "--smoke") {
  const suspended = { pending: "with_pending", suspended: "suspended", wake_once: "with_wake" };
  if (controlled) suspended.controlled = "controlled";
  if (!readyOnly) {
    for (const kind of Object.keys(suspended)) await load(kind);
    checkSuspension(kernels.get("wake_once"));
    if (controlled) checkControlled(kernels.get("controlled"));
  }
  const rows = readFileSync(trace ?? 0, "utf8").split("\n");
  assert.equal(rows[0], [
    "kind", "input", "events", "phase", "polls", "wake_by_ref", "wake", "completions",
    "frame_drops", "child_starts", "child_drops", "result", "trace",
  ].join("\t"));
  // Independently enumerate all histories, so dropping or duplicating a
  // row in the oracle is a failure even if the remaining rows all match.
  let row = 1;
  let matched = 0;
  for (const [kind, name] of Object.entries({ ...immediate, ...suspended })) {
    for (const input of inputs) {
      for (let length = 0; length <= 7; length++) {
        for (let code = 0; code < 3 ** length; code++) {
          const events = length ? code.toString(3).padStart(length, "0") : "";
          const expected = rows[row++];
          if (readyOnly && !Object.hasOwn(immediate, kind)) {
            assert(expected?.startsWith(`${kind}\t${input}\t${events || "-"}\t`),
              `Unexpected native history on row ${row}`);
            continue;
          }
          assert.equal(replay(kind, name, input, events), expected);
          matched++;
        }
      }
    }
  }
  assert.equal(rows.length, row + 1);
  assert.equal(rows[row], "");
  console.log(`Matched ${matched} native Rust asynchronous task traces.`);
}
