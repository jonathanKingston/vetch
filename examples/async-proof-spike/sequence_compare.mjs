// Match every bounded native history with an independently created JS task.
// The Rust oracle reads phases and drops from the actual two channel owners.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { createSequence } from "./driver.mjs";

const [file, path, ...extra] = process.argv.slice(2);
if (!file || !path || extra.length) {
  throw Error("usage: node sequence_compare.mjs MODULE.mjs TRACE.tsv");
}
const kernel = await import(pathToFileURL(file));
assert.equal(kernel.sequence.length, 2);
const rows = readFileSync(path, "utf8").split("\n");
assert.equal(rows[0], [
  "first", "second", "events", "phase", "polls", "frame_drops",
  "suspension_starts", "suspension_drops", "receiver_drops", "result", "trace",
].join("\t"));

function replay(inputs, events) {
  let polls = 0, notified = 0, finishes = 0, result = "-";
  const trace = [];
  const task = createSequence({
    ...kernel,
    sequence(a, b) {
      // Addition alone cannot detect reversed operands. Both receivers
      // must already be gone by the time the continuation runs.
      assert.equal(a, inputs[0]);
      assert.equal(b, inputs[1]);
      assert.deepEqual(task.lifecycle, {
        frameDrops: 0, suspensionStarts: 2, suspensionDrops: 2, receiverDrops: 2,
      });
      finishes++;
      return kernel.sequence(a, b);
    },
  }, "sequence");
  for (const event of events) {
    const live = task.phase !== 2 && task.phase !== 3;
    let token = "-";
    if (event === "0" && live) {
      const id = ++polls;
      const reply = task.poll({
        wakeByRef() {
          assert.equal(notified, 0, "extra wake");
          notified = id;
        },
        wake() { assert.fail("consuming wake"); },
      });
      assert.equal(typeof reply.ready, "boolean");
      token = (reply.ready ? "R" : "P") + id;
      if (reply.ready) {
        assert.equal(reply.value, reply.value >>> 0);
        result = reply.value;
      }
    } else if (event === "1" || event === "3") {
      const index = event === "1" ? 0 : 1;
      const waiting = task.phase === (index === 0 ? 1 : 5);
      const payload = waiting ? inputs[index] : ~inputs[index] >>> 0;
      const accepted = task.signal(index, payload);
      assert.equal(accepted, waiting);
      if (accepted) {
        assert.equal(notified, polls, "stale waker");
        token = "W" + notified;
        notified = 0;
      }
    } else if (event === "2") {
      assert.equal(task.cancel(), live);
      if (live) token = "C";
    }
    assert.equal(notified, 0, "unexpected wake");
    trace.push(token);
  }
  const { frameDrops, suspensionStarts, suspensionDrops, receiverDrops } = task.lifecycle;
  for (const count of [task.phase, frameDrops, suspensionStarts, suspensionDrops, receiverDrops]) {
    assert(Number.isInteger(count));
  }
  const row = [
    ...inputs, events || "-", task.phase, polls, frameDrops, suspensionStarts,
    suspensionDrops, receiverDrops, result, trace.join(",") || "-",
  ].join("\t");
  // Finish disposal even for a prefix ending with both receivers unpolled.
  const ready = task.phase === 2;
  assert.equal(task.cancel(), frameDrops === 0);
  const after = task.lifecycle;
  assert.equal(after.frameDrops, 1);
  assert.equal(after.receiverDrops, 2);
  assert.equal(after.suspensionDrops, suspensionStarts);
  assert.equal(after.suspensionStarts, suspensionStarts);
  assert.equal(notified, 0);
  assert.equal(finishes, Number(ready));
  return row;
}

let row = 1;
for (const pair of [[0, 1], [0xffff_ffff, 1], [1, 0xffff_fffe], [0x8000_0001, 0x8000_0002]]) {
  for (let length = 0; length <= 7; length++) {
    for (let code = 0; code < 4 ** length; code++) {
      const events = length ? code.toString(4).padStart(length, "0") : "";
      assert.equal(replay(pair, events), rows[row++]);
    }
  }
}
assert.equal(rows.length, row + 1);
assert.equal(rows[row], "");
console.log(`Matched ${row - 1} native two-receiver histories.`);
