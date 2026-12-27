import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

let generated = "";
for await (const data of process.stdin) generated += data;
const reference = process.env.LLBC_RENDER_ACTUAL_LEGACY;
const legacy = readFileSync(reference, "utf8");
const url = source => "data:text/javascript;base64," + Buffer.from(source).toString("base64");
const imports = new Set([...legacy.matchAll(/import \{ (\w+) as \$host\d+ \} from "\.\/dom-checked\.mjs";/g)].map(match => match[1]));
for (const [, binding] of generated.matchAll(/import \{ (\w+) as \$s\d+_host \} from "\.\/dom-checked\.mjs";/g)) imports.add(binding);
const host = url([...imports].map(name => `export function ${name}(...args) { return globalThis.hostCall(${JSON.stringify(name)}, args); }`).join("\n"));
function replaceImports(source) {
    return source.replace(/from "(\.\/[^"]+)"/g, (_, file) =>
        "from " + JSON.stringify(file === "./dom-checked.mjs" ? host : new URL(file, pathToFileURL(reference)).href));
}
const { render_fixture: shared } = await import(url(replaceImports(generated)));
const { oracle } = await import(url(replaceImports(legacy) + "\nexport { $f_apply as oracle };"));

const markers = new Set();
function run(render, test) {
    const {tasks, filter, editing, existing, fail, save = false, replace = false} = test;
    const trace = [];
    const ids = new Map(existing.map((id, n) => [30 + n, id]));
    const rows = [...ids.keys()];
    const failure = {fail};
    const selectors = new Map();
    let next = 100;
    let failureSeen = false;
    globalThis.hostCall = (name, args) => {
        trace.push([name, ...args]);
        if (name === fail) throw failure;
        const [a, b, c] = args;
        switch (name) {
        case "dom_query": {
            const key = JSON.stringify(args);
            if (!selectors.has(key)) selectors.set(key, b === ".todo-list" ? 19 : next++);
            return selectors.get(key);
        }
        case "dom_create": return next++;
        case "dom_id": ids.set(a, b); return;
        case "dom_get_id": return ids.get(a);
        case "dom_first_child": return rows[0] ?? 0;
        case "dom_next_sibling": return rows[rows.indexOf(a) + 1] ?? 0;
        case "dom_append": assert.equal(a, 19); rows.push(b); return;
        case "dom_insert_before": assert.equal(a, 19); rows.splice(rows.indexOf(c), 0, b); return;
        case "dom_remove": rows.splice(rows.indexOf(a), 1); return;
        case "dom_write_json":
            assert.equal(a, "todos-rust-llbc");
            assert.deepEqual(b, {
                version: 1, next_id: 100,
                tasks: tasks.map(([id, done, title]) => ({id, completed: done, title})),
            });
            if (replace) app.model = {tasks: [{id: 9, done: true, title: "new"}], next_id: 10, filter: 0};
            return;
        case "dom_hidden":
        case "dom_number_text":
        case "dom_attribute":
        case "dom_focus":
        case "dom_html":
        case "dom_set_checked":
        case "dom_set_value":
        case "dom_text": return;
        default: assert.fail("unexpected host: " + name);
        }
    };
    const app = {
        model: {tasks: tasks.map(([id, done, title]) => ({id, done, title})), next_id: 100, filter},
        editing: editing === null ? null : {value: editing},
        listeners: [],
    };
    try { render(app, save); } catch (error) {
        assert.equal(error, failure);
        failureSeen = true;
    }
    if (failureSeen) markers.add(fail);
    return { trace, rows: rows.map(row => ids.get(row)), failureSeen };
}

const tasks = [[1, false, "A"], [3, true, "B"], [5, false, "e\u0301🦀"]];
const cases = [
    {tasks: [], filter: 0, editing: null, existing: [2]},
    {tasks, filter: 0, editing: 1, existing: []},
    {tasks, filter: 0, editing: 3, existing: [0, 2, 3, 6]},
    {tasks, filter: 1, editing: 3, existing: [1, 3]},
    {tasks, filter: 2, editing: null, existing: [3, 4, 5]},
    {tasks, filter: 0, editing: 1, existing: [1], fail: "dom_set_value"},
    {tasks, filter: 0, editing: null, existing: [0], fail: "dom_next_sibling"},
    {tasks, filter: 0, editing: null, existing: [], fail: "dom_first_child"},
    {tasks, filter: 1, editing: 5, existing: [1], save: true},
    {tasks, filter: 0, editing: null, existing: [1], save: true, replace: true},
    {tasks, filter: 0, editing: null, existing: [], save: true, fail: "dom_write_json"},
];
for (const [index, test] of cases.entries()) {
    assert.deepEqual(run((app, save) => shared(app, Number(save)), test), run(oracle, test), "renderer history " + index);
}
assert.deepEqual([...markers], ["dom_set_value", "dom_next_sibling", "dom_first_child", "dom_write_json"]);
