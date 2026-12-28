// Check emitted boundaries with actual host imports, independent of page setup.
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const events = await import(pathToFileURL(process.argv[2]));
const fetchApp = await import(pathToFileURL(process.argv[3]));
const app = { events: 5 };
assert.equal(events.unmount(app), undefined);
assert.deepEqual(app, { events: 0 });
for (const bad of [null, {}, { events: -1 }, { events: 2 ** 32 }, Object.create({ events: 3 })]) {
  assert.throws(() => events.unmount(bad), /Invalid Rust value/);
}

let reads = 0;
const changing = {
  get settled() {
    // Pass the entry check, then supply an out-of-type value at the Rust read.
    return ++reads === 1 ? true : 1;
  },
};
assert.throws(() => fetchApp.unmount(changing), /Expected a Rust bool/);
assert.equal(reads, 2);
