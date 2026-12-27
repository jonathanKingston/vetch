import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
const path = process.env.LLBC_CHANGE_CLICK_LEGACY;
const source = readFileSync(path, "utf8");
const data = js => "data:text/javascript;base64," + Buffer.from(js).toString("base64");
const imports = [...source.matchAll(/import \{ (\w+) as \$host\d+ \} from "\.\/dom-checked\.mjs";/g)];
const mocked = data(imports.map(([,name]) => 'export function ' + name + '(...args) { return globalThis.hostCall("' + name + '", args); }').join("\n"));
const legacy = await import(data(source.replace(/from "(\.\/[^"]+)"/g, (_,file) =>
  "from " + JSON.stringify(file === "./dom-checked.mjs" ? mocked : new URL(file,pathToFileURL(path)).href))
  + "\nexport { $f_change$104 as change, $f_click as click };"));
let compiled = "";
for await (const chunk of process.stdin) compiled += chunk;
const generated = await import(data(compiled));
const row = (id,done) => ({id,done,title:"test"});
const model = tasks => ({tasks,next_id:97,filter:0});
// The caller comparison starts after public argument validation. The frozen
// helper is private, whereas the fixture invokes Core through an exported driver.
function collect(module, privateEntry) {
  const results = [];
  for (const mode of ["all-first", "all-checked-throws", "all-model-throws", "toggle-miss", "toggle-none",
    "toggle-some", "clear-first-changed", "clear-first-unchanged", "destroy-none", "destroy-some", "click-miss"]) {
    const trace = [], marker = {mode};
    const old = model([row(3,mode === "clear-first-changed" || mode === "destroy-some")]);
    const replacement = model([]);
    let active = old;
    let armed = privateEntry;
    const app = {
      get model() {
        if (armed) {
          trace.push(active === old ? "old model" : "new model");
          if (mode === "all-model-throws") throw marker;
        }
        return active;
      },
      get editing() { if (armed) trace.push("editing"); return null; },
    };
    globalThis.hostCall = (name,args) => {
      switch(name) {
        case "dom_closest": {
          assert.equal(args[0],7);
          armed = true;
          const selector = args[1];
          trace.push(selector);
          switch(selector) {
            case ".toggle-all": return mode.startsWith("all-") ? 11 : 0;
            case ".toggle": return ["toggle-none","toggle-some"].includes(mode) ? 11 : 0;
            case ".clear-completed": return mode.startsWith("clear-") ? 11 : 0;
            case ".destroy": return mode.startsWith("destroy-") ? 11 : 0;
            case "li[data-id]": return 11;
            default: throw new Error(selector);
          }
        }
        case "dom_checked":
          assert.deepEqual(args,[11]); trace.push("checked");
          if (mode==="all-checked-throws") throw marker;
          active=replacement;
          return true;
        case "dom_get_id":
          assert.deepEqual(args,[11]); trace.push("id");
          return mode.endsWith("some") ? 3 : 0;
        case "dom_write_json":
          assert.equal(args[0],"todos-rust-llbc"); trace.push("persist");
          assert.deepEqual(args[1].tasks, active.tasks.map(({id,done,title})=>({id,completed:done,title})));
          return;
        case "test_persist":
          trace.push("persist");
          return;
        case "test_render":
        case "dom_query":
          trace.push("render");
          throw marker;
        default:
          throw Error(name);
      }
    };
    const run = () => (mode.startsWith("all-") || mode.startsWith("toggle-") ? module.change : module.click)(app,privateEntry ? {raw:7} : 7);
    if (mode.endsWith("miss")) assert.equal(run(), undefined);
    else assert.throws(run, error=>error===marker);
    const expected = {
      "all-first":[".toggle-all","old model","checked","new model","persist","new model","editing","render"],
      "all-checked-throws":[".toggle-all","old model","checked"],
      "all-model-throws":[".toggle-all","old model"],
      "toggle-miss":[".toggle-all",".toggle"],
      "toggle-none":[".toggle-all",".toggle","li[data-id]","id","old model","editing","render"],
      "toggle-some":[".toggle-all",".toggle","li[data-id]","id","old model","old model","persist","old model","editing","render"],
      "clear-first-changed":[".clear-completed","old model","old model","persist","old model","editing","render"],
      "clear-first-unchanged":[".clear-completed","old model","old model","editing","render"],
      "destroy-none":[".clear-completed",".destroy","li[data-id]","id","old model","editing","render"],
      "destroy-some":[".clear-completed",".destroy","li[data-id]","id","old model","old model","persist","old model","editing","render"],
      "click-miss":[".clear-completed",".destroy"],
    };
    assert.deepEqual(trace,expected[mode]);
    assert.deepEqual(old.tasks.map(task=>task.done), ["clear-first-changed","destroy-some"].includes(mode) ? []
      : [mode === "all-first" || mode === "toggle-some"]);
    assert.deepEqual(replacement.tasks,[]);
    results.push({mode,trace,oldDone:old.tasks.map(task=>task.done),retainedException:!mode.endsWith("miss")});
  }
  return results;
}
assert.deepEqual(collect(generated,false),collect(legacy,true));
