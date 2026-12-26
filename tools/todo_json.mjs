// Check the emitted TodoMVC snapshot JSON: encode writes exactly what
// JSON.stringify writes, and decode preserves the existing snapshot grammar.
// usage: node tools/todo_json.mjs MODULE (emitted from tools/todo_json_fixture.rs)
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const { decode, encode } = await import(pathToFileURL(process.argv[2]));
const chars = ["a", "é", "🦀", "\"", "\\", "/", "\u2028", "\u007f", " ", "u", "0"];
for (let code = 0; code < 32; code++) chars.push(String.fromCharCode(code));
const numbers = [0, 1, 9, 10, 99, 100, 429496729, 429496730, 4294967289, 4294967295, 1000000000];
let seed = 7;
const next = n => (seed = (seed * 1103515245 + 12345) % 2147483648) % n;
const pick = values => values[next(values.length)];
for (let round = 0; round < 2000; round++) {
  const tasks = Array.from({ length: next(4) }, () => ({
    id: pick(numbers),
    completed: next(2) === 1,
    title: Array.from({ length: next(8) }, () => pick(chars)).join(""),
  }));
  const value = { version: pick(numbers), next_id: pick(numbers), tasks };
  const text = JSON.stringify(value);
  assert.equal(encode(value), text);
  assert.deepEqual(decode(text), { value });
}
const stored = String.raw`{"version":1,"next_id":3,"tasks":[{"id":1,"completed":false,"title":"a\"b\\"},{"id":2,"completed":true,"title":"\n"}]}`;
assert.deepEqual(decode(stored).value.tasks.map(task => task.title), ['a"b\\', "\n"]);
// A matched digit must leave the next field and the original title spelling intact.
const lastTask = stored.replace('"id":2', '"id":4294967295');
for (const [raw, title] of [["\\n", "\n"], ["\n", "\n"], ["\0", "\0"], ["\\u0000", "\0"], ["😀", "😀"]]) {
  const task = decode(lastTask.replace("\\n", raw)).value.tasks[1];
  assert.deepEqual(task, { id: 4294967295, completed: true, title });
}
for (const invalid of [
  lastTask.replace("4294967295", "42949672950"),
  lastTask.replace("4294967295", "4294967295x"),
  lastTask.replace("\\n", "\\/"),
  lastTask.replace("\\n", "\\u000a"),
  lastTask.replace("\\n", "\\ud83d\\ude00"),
  "", "{}", stored.slice(0, -1), `${stored} `, ` ${stored}`, JSON.stringify(JSON.parse(stored), null, 1),
  stored.replace('"version":1', '"version":01'),
  stored.replace('"version":1', '"version":4294967296'),
  stored.replace('"version":1', '"version":-1'),
  stored.replace('"version":1', '"version":'),
  stored.replace("false", "fals"),
  stored.replace(String.raw`\n`, String.raw`\u000A`),
  stored.replace(String.raw`\n`, String.raw`\x`),
  stored.replace('"a', "a"),
  stored.replace("}]}", "},]}"),
]) assert.equal(decode(invalid), null, invalid);
console.log("Todo snapshot encoding and decoder boundary cases passed.");
