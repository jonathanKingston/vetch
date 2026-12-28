import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, module, ...names] = process.argv.slice(2);
const js = await import(pathToFileURL(module));
assert.deepEqual(names, ["pop_twice"]);
assert.deepEqual(Object.keys(js), names);

// b = 429496729 leaves room for a = 5. One step further in either argument
// tests addition overflow or multiplication overflow respectively.
const max = 0xffffffff;
const values = [0, 1, 2, 5, 6, 9, 10, 11, 1234, 429496728, 429496729, 429496730, max - 10, max - 9, max];
const rows = values.flatMap(a => values.map(b => [a, b]));
const input = rows.map(([a, b]) => `pop_twice\t${a}\t${b}\n`).join("");
const replies = execFileSync(native, { input, encoding: "utf8" }).trimEnd().split("\n");
assert.equal(replies.length, rows.length);
for (const [i, [a, b]] of rows.entries()) {
  const label = `pop_twice(${a}, ${b})`;
  const exact = b * 10 + a; // Exact in JS for every u32 pair.
  assert.equal(replies[i], exact > max ? "panic" : String(exact), label);
  if (replies[i] === "panic") {
    assert.throws(() => js.pop_twice(a, b), { name: "Error", message: "Rust panic" }, label);
  } else {
    assert.equal(js.pop_twice(a, b), Number(replies[i]), label);
  }
}

assert.throws(() => js.pop_twice(), RangeError);
assert.throws(() => js.pop_twice(0), RangeError);
for (const x of [-1, 2 ** 32, 0.25, NaN, Infinity, -Infinity, null, undefined, "2", false, 0n, [], {}]) {
  assert.throws(() => js.pop_twice(x, 0), RangeError);
  assert.throws(() => js.pop_twice(0, x), RangeError);
}
console.log(`Rust and shared JavaScript agree on ${rows.length} pop_twice cases.`);
