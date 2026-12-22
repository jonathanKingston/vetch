// The pin exposes negation as an opaque core method. Check both the
// declaration set and its LLBC provenance before importing the word models.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {bindCheckedNeg, bindWordNegations, bindWrappingNeg} from "../aeneas_wrapping_neg_binding.mjs";

const [source, llbc, ...names] = process.argv.slice(2);
const model = readFileSync(source, "utf8");
const methods = new Map([
  ["checked_neg_i32", "I32.checked_neg"],
  ["wrapping_neg_i32", "I32.wrapping_neg"],
  ["wrapping_neg_u32", "U32.wrapping_neg"],
]);
const expected = names.map(n => methods.get(n));
assert(names.length && expected.every(Boolean));
const declarations = [...model.matchAll(/^axiom core\.num\.(\w+\.\w+) :/gm)].map(m => m[1]);
assert.deepEqual(declarations.sort(), expected.sort());
const checked = names.includes("checked_neg_i32");
const link = checked ? (names.length > 1 ? bindWordNegations : bindCheckedNeg) : bindWrappingNeg;
process.stdout.write(link(model, JSON.parse(readFileSync(llbc, "utf8"))));
