// Compare the complete isolated render against the private production body.
// Only a scratch copy of the reference exposes a further export. Both targets
// import the same recording host from the ordinary checked module specifier.
import assert from "node:assert/strict";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [dist, generated, output] = process.argv.slice(2).map(path => resolve(path));
mkdirSync(output);
const file = name => join(output, name);
const legacy = readFileSync(join(dist, "todo-dom.mjs"), "utf8");
const imports = [...legacy.matchAll(/^import \{ (\w+) as \$host\d+ \} from "\.\/dom-checked\.mjs";$/gm)];
assert.ok(imports.length);
writeFileSync(file("dom-checked.mjs"), imports.map(([,name]) =>
    `export function ${name}(...args){return globalThis.observe("${name}",args)}`).join("\n"));
copyFileSync(join(dist,"scalar.mjs"), file("scalar.mjs"));
writeFileSync(file("reference.mjs"), legacy + "\nexport { $f_render as render };\n");
copyFileSync(generated, file("render.mjs"));
const {render} = await import(pathToFileURL(file("reference.mjs")));
const {render_fixture: compiled} = await import(pathToFileURL(file("render.mjs")));
const reference = app => render(app.model, app.editing);
const result = new Set(["dom_query","dom_create","dom_attribute","dom_focus","dom_append","dom_insert_before"]);

function run(fn, test, at = -1, kind = "") {
    const {tasks, filter, editing, existing} = test;
    const trace = [];
    const ids = new Map(existing.map((id,n) => [n + 30, id]));
    const rows = [...ids.keys()];
    const seen = new Map();
    let next = 100;
    let outcome = "returned";
    const marker = {};
    const app = {
        model: {tasks: tasks.map(([id, done, title]) => ({id, done, title})), next_id: 100, filter},
        editing: editing === null ? null : {value: editing},
        listeners: [],
    };
    globalThis.observe = (op, args) => {
        const i = trace.length;
        trace.push([op,...args]);
        if (i === at) {
            if (kind === "throw") throw marker;
            if (kind === "error") return {err:{name:"InvalidStateError"}};
            if (kind === "missing") return {ok:0};
            if (kind === "malformed") return {ok:1,err:{name:"bad"}};
        }
        if (test.replace && !i) {
            // The View is already detached at the first DOM call.
            app.model.tasks.splice(0);
            app.model.filter = 2;
            app.editing = null;
        }
        const [a,b,c] = args;
        switch (op) {
        case "dom_query": {
            const key = JSON.stringify(args);
            if (!seen.has(key)) seen.set(key,b === ".todo-list" ? 19 : next++);
            return {ok:seen.get(key)};
        }
        case "dom_create": assert.equal(a,"li"); return {ok:next++};
        case "dom_id": ids.set(a,b); return;
        case "dom_get_id": return ids.get(a);
        case "dom_first_child": assert.equal(a,19); return rows[0] ?? 0;
        case "dom_next_sibling": assert.ok(rows.includes(a)); return rows[rows.indexOf(a)+1] ?? 0;
        case "dom_remove": assert.ok(rows.includes(a)); rows.splice(rows.indexOf(a),1); return;
        case "dom_append": assert.equal(a,19); rows.push(b); return {ok:undefined};
        case "dom_insert_before":
            assert.equal(a,19); assert.ok(rows.includes(c));
            rows.splice(rows.indexOf(c),0,b); return {ok:undefined};
        case "dom_attribute":
        case "dom_focus": return {ok:undefined};
        case "dom_scroll_into_view_with_options":
            assert.deepEqual(trace[i-1],["dom_focus",a]);
            assert.deepEqual(args.slice(1),[0,4,0,0]); return;
        case "dom_hidden":
        case "dom_number_text":
        case "dom_text":
        case "dom_html":
        case "dom_set_checked":
        case "dom_set_value": return;
        default: assert.fail("unexpected renderer operation " + op);
        }
    };
    try { fn(app); } catch (error) {
        if (error === marker) outcome = "original";
        else if (error.constructor === Error && error.message === "Rust panic") outcome = "panic";
        else if (kind === "malformed" && error instanceof TypeError) outcome = "invalid";
        else throw error;
    }
    return {trace,rows:rows.map(handle => [handle,ids.get(handle)]),outcome};
}

const tasks = [[1,false,""],[3,true,"<& \"'\\\n"],[5,false,"e\u0301🦀"]];
const cases = [
    {tasks:[], filter:0, editing:null, existing:[1,2]},
    {tasks, filter:0, editing:3, existing:[0,2,3,6]},
    {tasks, filter:0, editing:1, existing:[], replace:true},
    {tasks, filter:1, editing:3, existing:[1,3]},
    {tasks, filter:2, editing:3, existing:[1,3,5]},
    {tasks:[[1,false,"one"]],filter:1, editing:1, existing:[1]},
    {tasks:[[1,true,"one"]],filter:0, editing:null, existing:[1]},
    {tasks:[[0xffffffff,true,"🦀"]],filter:2,editing:0xffffffff,existing:[]},
];
const counts = {success:0,thrown:0,returnedError:0,missing:0,malformed:0};
for (const test of cases) {
    const normal = run(reference,test);
    assert.equal(normal.outcome,"returned");
    assert.deepEqual(run(compiled,test),normal);
    const visible=test.tasks.filter(([,done])=>!test.filter || (test.filter===2)===done).map(([id])=>id);
    assert.deepEqual(normal.rows.map(([,id])=>id),visible);
    for (const [handle,id] of normal.rows) {
        if(test.existing.includes(id)) assert.equal(handle,30+test.existing.indexOf(id));
    }
    counts.success++;
    for (const [index,[op]] of normal.trace.entries()) {
        const compare = (kind,outcome) => {
            const actual=run(compiled,test,index,kind);
            assert.deepEqual(actual,run(reference,test,index,kind),op+" "+kind+" at "+index);
            assert.equal(actual.outcome,outcome);
            assert.deepEqual(actual.trace,normal.trace.slice(0,index+1));
        };
        compare("throw","original");
        counts.thrown++;
        if (op==="dom_query") { compare("missing","panic"); counts.missing++; }
        if (result.has(op)) {
            compare("error","panic");
            counts.returnedError++;
            const invalid=run(compiled,test,index,"malformed");
            assert.equal(invalid.outcome,"invalid");
            assert.equal(invalid.trace.length,index+1);
            counts.malformed++;
        }
    }
}
console.log(JSON.stringify(counts));
