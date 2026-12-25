import * as dom from "./dom-checked.mjs";

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", {fatal: true, ignoreBOM: true});
let wasm, staged, loaded, toWrite;
const memory = (ptr, len) => new Uint8Array(wasm.memory.buffer, ptr >>> 0, len >>> 0);
const text = (ptr, len) => decoder.decode(memory(ptr, len));
const stage = value => (staged = encoder.encode(value)).length;
const copy = ptr => {
  memory(ptr, staged.length).set(staged);
  staged = undefined;
};
const u32 = n => n >>> 0;
const imports = {
w_dom_query: (root, selectorPtr, selectorLen) => dom.dom_query(root >>> 0, text(selectorPtr, selectorLen)),
w_dom_create: (tagPtr, tagLen) => dom.dom_create(text(tagPtr, tagLen)),
w_dom_closest: (event, selectorPtr, selectorLen) => dom.dom_closest(event >>> 0, text(selectorPtr, selectorLen)),
w_dom_html: (node, htmlPtr, htmlLen) => dom.dom_html(node >>> 0, text(htmlPtr, htmlLen)),
w_dom_text: (node, textPtr, textLen) => dom.dom_text(node >>> 0, text(textPtr, textLen)),
w_dom_number_text: (node, number) => dom.dom_number_text(node >>> 0, number >>> 0),
w_dom_append: (parent, child) => dom.dom_append(parent >>> 0, child >>> 0),
w_dom_insert_before: (parent, child, next) => dom.dom_insert_before(parent >>> 0, child >>> 0, next >>> 0),
w_dom_first_child: (node) => dom.dom_first_child(node >>> 0),
w_dom_next_sibling: (node) => dom.dom_next_sibling(node >>> 0),
w_dom_remove: (node) => dom.dom_remove(node >>> 0),
w_dom_attribute: (node, namePtr, nameLen, valuePtr, valueLen) => dom.dom_attribute(node >>> 0, text(namePtr, nameLen), text(valuePtr, valueLen)),
w_dom_id: (node, id) => dom.dom_id(node >>> 0, id >>> 0),
w_dom_get_id: (node) => dom.dom_get_id(node >>> 0),
w_dom_hidden: (node, value) => dom.dom_hidden(node >>> 0, !!value),
w_dom_checked: (node) => dom.dom_checked(node >>> 0),
w_dom_set_checked: (node, value) => dom.dom_set_checked(node >>> 0, !!value),
w_dom_value_len: (node) => stage(dom.dom_value(node >>> 0)),
w_dom_value_copy: copy,
w_dom_set_value: (node, valuePtr, valueLen) => dom.dom_set_value(node >>> 0, text(valuePtr, valueLen)),
w_dom_focus: (node) => dom.dom_focus(node >>> 0),
w_dom_key_len: (event) => stage(dom.dom_key(event >>> 0)),
w_dom_key_copy: copy,
w_dom_prevent_default: (event) => dom.dom_prevent_default(event >>> 0),
w_dom_hash_len: () => stage(dom.dom_hash()),
w_dom_hash_copy: copy,
w_dom_text_eq: (leftPtr, leftLen, rightPtr, rightLen) => dom.dom_text_eq(text(leftPtr, leftLen), text(rightPtr, rightLen)),
w_dom_listen: (node, kindPtr, kindLen, action) => dom.dom_listen(node >>> 0, text(kindPtr, kindLen), action >>> 0),
w_dom_unlisten: (listener) => dom.dom_unlisten(listener >>> 0),
  w_load(p,n) {
    loaded = dom.dom_read_json(text(p,n))?.value;
    return loaded !== undefined;
  },
  w_version: () => loaded.version,
  w_next_id: () => loaded.next_id,
  w_count: () => loaded.tasks.length,
  w_task_id: i => loaded.tasks[i].id,
  w_task_done: i => loaded.tasks[i].completed,
  w_title_len: i => stage(loaded.tasks[i].title),
  w_title_copy: copy,
  w_save_begin: (p,n,version,next_id) => {
    toWrite = {key:text(p,n), value:{version:u32(version),next_id:u32(next_id),tasks:[]}};
  },
  w_save_task: (id,done,p,n) => {
    toWrite.value.tasks.push({id:u32(id),completed:!!done,title:text(p,n)});
  },
  w_save_end: () => {
    const {key,value} = toWrite;
    toWrite = undefined;
    dom.dom_write_json(key,value);
  },
};
const url = new URL("./todo-rust.wasm", import.meta.url);
const response = await fetch(url);
if (!response.ok) throw new Error(`Rust TodoMVC Wasm download failed: ${response.status}`);
const {instance} = await WebAssembly.instantiate(await response.arrayBuffer(), {env: imports});
wasm = instance.exports;
globalThis.stopRustTodo = dom.start(wasm.todo_mount, wasm.todo_on_event, wasm.todo_unmount);
document.documentElement.dataset.todoBackend = "rust-wasm";
