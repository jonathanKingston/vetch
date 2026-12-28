// Compare checked Core and each JavaScript path independently with native Rust.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { checkRecordValues } from "./record_values.mjs";

const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
const sourceProfiles = ["direct", "shared", "legacy"];
const pairs = values => values.flatMap(n => [[n, false], [n, true]]);
const cases = pairs([0, 1, 7, 9, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff]);
const requests = {
  snapshot: cases,
  rewrite: cases.flatMap(args => [false, true].map(choose => [...args, choose])),
  keywords: pairs([0, 1, 0xfffffffe, 0xffffffff]),
};

function run(command, args, input) {
  const r = spawnSync(command, args, { input, encoding: "utf8" });
  assert.equal(r.status, 0, r.stderr);
  return r.stdout.trim().split("\n");
}

function expected(kind, row) {
  if (row === "panic") return row;
  const fields = row.split(" ");
  assert.equal(fields.length, kind === "keywords" ? 2 : 7);
  const flag = i => {
    assert(["true", "false"].includes(fields[i]));
    return fields[i] === "true";
  };
  if (kind === "keywords") return { type: Number(fields[0]), default: flag(1) };
  const counter = i => ({ count: Number(fields[i]), enabled: flag(i + 4) });
  return { before: counter(0), after: counter(1), alias: counter(2), observed: Number(fields[3]) };
}

for (const [kind, samples] of Object.entries(requests)) {
  const c = config[kind];
  const profiles = kind === "snapshot" ? ["handbuilt", ...sourceProfiles] : sourceProfiles;
  assert.equal(samples.length, { snapshot: 16, rewrite: 32, keywords: 8 }[kind]);
  const lines = samples.map(args => args.join(" ") + "\n");
  const native = run(config.native, [kind], lines.join(""));
  const core = run(config.checker, ["llbc", c.llbc, c.manifest], lines.map(s => "0 " + s).join(""));
  assert.equal(native.length, samples.length);
  assert.equal(core.length, samples.length);
  const controls = native.map((row, i) => {
    const value = expected(kind, row);
    assert.deepEqual(core[i] === "panic" ? "panic" : JSON.parse(core[i]), value, kind + " Core " + lines[i]);
    return value;
  });
  assert.equal(new Set(profiles.map(p => c[p])).size, profiles.length);
  for (const profile of profiles) {
    const api = await import(pathToFileURL(c[profile]));
    assert.deepEqual(Object.keys(api), kind === "snapshot" ? ["empty", "snapshot"] : [kind]);
    const fn = api[kind];
    for (const [i, args] of samples.entries()) {
      const label = profile + " " + kind + " " + lines[i];
      if (controls[i] === "panic") {
        assert.throws(() => fn(...args), e => e.constructor === Error && e.message === "Rust panic", label);
      } else {
        assert.deepEqual(fn(...args), controls[i], label);
      }
    }
    if (kind === "snapshot") checkRecordValues(api, samples, controls, profile);
    if (kind === "rewrite") {
      for (const choose of [false, true]) {
        const value = fn(-0, true, choose);
        assert(Object.is(value.alias.count, -0), profile);
        assert(Object.is(value.observed, choose ? 2 : -0), profile);
      }
      let touched = 0;
      const hostile = { valueOf() { touched++; return 1; } };
      assert.throws(() => fn(0xffffffff, true, hostile), TypeError, profile);
      assert.equal(touched, 0);
    }
  }
  if (kind === "snapshot") {
    const empty = run(config.checker, ["llbc", c.llbc, c.manifest], "1\n");
    assert.equal(empty.length, 1);
    assert.deepEqual(JSON.parse(empty[0]), {});
  }
  console.log(samples.length + " " + kind + " cases matched Rust in Core and JS (" + profiles.join(", ") + ").");
}
