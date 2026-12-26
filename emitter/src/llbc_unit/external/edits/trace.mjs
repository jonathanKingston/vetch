import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const moduleUrl = source => "data:text/javascript;base64," + Buffer.from(source).toString("base64");
const path = process.env.LLBC_EDITS_LEGACY;
const legacySource = readFileSync(path, "utf8");
const imports = [...legacySource.matchAll(/import \{ (\w+) as \$host\d+ \} from "\.\/dom-checked\.mjs";/g)];
const redirected = moduleUrl(imports.map(([, name]) =>
  'export function ' + name + '(...args){return globalThis.hostCall("' + name + '",args)}'
).join("\n"));
const legacy = await import(moduleUrl(legacySource.replace(/from "(\.\/[^"]+)"/g, (_, file) =>
  "from " + JSON.stringify(file === "./dom-checked.mjs" ? redirected : new URL(file, pathToFileURL(path)).href))
  + "\nexport { $f_begin_edit as begin, $f_finish_edit as finish, $f_keyboard as keyboard };"));

let compiled = "";
for await (const chunk of process.stdin) compiled += chunk;
// Compare private callers. The first three Core functions are fixture drivers
// that turn an ordinary numeric handle into the owned Event carrier.
const functions = [...compiled.matchAll(/\bfunction\s+(\$s\d+_kernel)\s*\(/g)].map(match => match[1]);
assert.equal(functions.length, 11, "expected one Oxc kernel per fixture function");
const generated = await import(moduleUrl(compiled +
  '\nexport { ' + functions[0] + ' as rawBegin, ' + functions[1] + ' as rawFinish, ' + functions[2] + ' as rawKeyboard };'));

const cases = {
  begin: ["success", "miss", "no-target", "setter-throws", "target-throws"],
  finish: [
    "absent", "different-id", "raw-string", "wrapper-reread", "payload-throws", "no-target", "no-editor",
    "cancel", "save", "value-throws", "late-model", "model-throws", "title-throws", "persist-throws",
  ],
  keyboard: [
    "idle", "outside", "other-key", "enter", "escape", "key-throws",
    "first-compare-throws", "second-compare-throws", "prevent-throws", "prevent-clears",
  ],
};

function observe(arm, mode, reference) {
  const trace = [];
  const marker = { arm, mode };
  let probes = 0;
  const selected = {
    get value() {
      trace.push("editing.value");
      if (mode === "payload-throws") throw marker;
      return mode === "raw-string" ? "3" : 3;
    },
  };
  let editing = ["idle", "absent"].includes(mode) ? null : selected;
  const createModel = label => {
    let title = label;
    return {
      tasks: [{
        id: 3, done: false,
        get title() { return title; },
        set title(next) {
          trace.push("title:" + label + "=" + next);
          if (mode === "title-throws") throw marker;
          title = next;
        },
      }],
      next_id: 4, filter: 0,
    };
  };
  const old = createModel("old"), newModel = createModel("new");
  let current = old;
  const app = {
    get editing() {
      trace.push("editing");
      if (mode === "wrapper-reread" && probes++ === 0) return { value: 99 };
      return editing;
    },
    set editing(value) {
      trace.push(value === null ? "set:null" : "set:" + value.value);
      if (mode === "setter-throws") throw marker;
      editing = value;
    },
    get model() {
      trace.push(current === old ? "old model" : "new model");
      if (mode === "model-throws") throw marker;
      return current;
    },
  };
  globalThis.hostCall = (name, args) => {
    switch (name) {
      case "dom_closest": {
        const [raw, selector] = args;
        assert.equal(raw, 7);
        trace.push(selector);
        if (["miss", "outside"].includes(mode)) return 0;
        if (selector === "li[data-id]") {
          if (mode === "target-throws") throw marker;
          return mode === "no-target" ? 0 : 11;
        }
        if (selector === ".edit") return mode === "no-editor" ? 0 : 12;
        assert.equal(selector, ".todo-list label");
        return 13;
      }
      case "dom_get_id":
        trace.push("target.id");
        assert.deepEqual(args, [11]);
        return mode === "different-id" ? 27 : 3;
      case "dom_value":
        trace.push("value");
        assert.deepEqual(args, [12]);
        if (mode === "value-throws") throw marker;
        if (mode === "late-model") current = newModel;
        return "updated";
      case "dom_key":
        trace.push("key");
        assert.deepEqual(args, [7]);
        if (mode === "key-throws") throw marker;
        return mode === "other-key" ? "Space" : ["escape", "second-compare-throws"].includes(mode) ? "Escape" : "Enter";
      case "dom_text_eq": {
        const [key, label] = args;
        trace.push("compare:" + label);
        if (mode === "first-compare-throws" || (mode === "second-compare-throws" && label === "Escape")) throw marker;
        return key === label;
      }
      case "dom_prevent_default":
        trace.push("prevent");
        assert.deepEqual(args, [7]);
        if (mode === "prevent-throws") throw marker;
        if (mode === "prevent-clears") editing = null;
        return;
      case "dom_write_json":
        assert.equal(args[0], "todos-rust-llbc");
        assert.equal(args[1].tasks[0].title, "updated");
        // Fall through to the fixture consumer.
      case "test_save":
        trace.push("persist");
        if (mode === "persist-throws") throw marker;
        return;
      case "dom_query":
      case "test_render":
        trace.push("render");
        throw marker;
      default:
        throw Error(name);
    }
  };
  const entries = reference
    ? [legacy.begin, legacy.finish, legacy.keyboard]
    : [generated.rawBegin, generated.rawFinish, generated.rawKeyboard];
  const entry = entries[["begin", "finish", "keyboard"].indexOf(arm)];
  const event = reference ? { raw: 7 } : 7;
  let failed = false;
  try {
    const save = mode !== "cancel";
    assert.equal(entry(app, event, reference ? save : Number(save)), undefined);
  } catch (error) {
    assert.equal(error, marker, arm + " " + mode);
    failed = true;
  }
  return {
    trace, failed, titles: [old.tasks[0].title, newModel.tasks[0].title],
    editing: editing === selected ? "original" : editing === null ? null : editing.value,
  };
}

for (const [arm, modes] of Object.entries(cases)) {
  for (const mode of modes) {
    assert.deepEqual(observe(arm, mode, false), observe(arm, mode, true), arm + " " + mode);
  }
}
