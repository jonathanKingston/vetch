// Generated from BrowserBoundary.lean and BrowserPlatform.lean.
let frame;
let nextHandle = 1;

function scopeCall(scope, callback, event) {
  const previous = frame;
  frame = { scope, values: new Map() };
  try {
    return event ? callback(put(event)) : callback();
  } finally {
    frame = previous;
  }
}

function put(value) {
  if (value == null) return 0;
  if (nextHandle > 0xffffffff) throw new RangeError("DOM handle exhausted");
  const handle = nextHandle++;
  frame.values.set(handle, value);
  return handle;
}

function get(id, kind) {
  const value = frame?.values.get(id);
  if (!(value instanceof kind)) throw new TypeError(`Invalid DOM handle: expected ${kind.name}`);
  return value;
}

const element = id => get(id, Element);
const input = id => get(id, HTMLInputElement);
// Web IDL accessors perform native brand checks across browser realms.
function eventProperty(id, prototype, property) {
  const { get } = Object.getOwnPropertyDescriptor(prototype, property);
  return get.call(frame?.values.get(id));
}

export function start(mount, onEvent, unmount) {
  const pending = [];
  let busy = true;
  let stopped = false;
  let app;
  const scope = {
    listeners: new Map(),
    nextListener: 1,
    dispatch(action, event) {
      if (stopped) return;
      pending.push([action, event]);
      drain();
    },
  };

  function drain() {
    if (busy) return;
    busy = true;
    try {
      while (pending.length) {
        const [action, event] = pending.shift();
        scopeCall(scope, id => onEvent(app, action, id), event);
      }
    } finally {
      pending.length = 0;
      busy = false;
    }
  }

  function dispose() {
    for (const detach of scope.listeners.values()) detach();
    scope.listeners.clear();
  }

  try {
    app = scopeCall(scope, mount);
    busy = false;
    drain();
  } catch (error) {
    stopped = true;
    dispose();
    throw error;
  }

  return function stop() {
    if (stopped) return;
    stopped = true;
    try {
      scopeCall(scope, () => unmount(app));
    } finally {
      dispose();
    }
  };
}

function checked(value, valid, type) {
  if (!valid) throw new TypeError(`Invalid DOM boundary value: expected ${type}`);
  return value;
}
function boundary(call, params, result) {
  return (...args) => {
    checked(args.length, args.length === params.length, "arity");
    return result(call(...params.map((guard, i) => guard(args[i]))));
  };
}
function u32(value) {
  return checked(value, Number.isInteger(value) && value >= 0 && value <= 0xffffffff, "u32");
}
function bool(value) {
  return checked(value, typeof value === "boolean", "bool");
}
function text(value) {
  return checked(value, typeof value === "string" && value.isWellFormed(), "text");
}
function unit(value) {
  return checked(value, value === undefined, "unit");
}
function record(value, keys) {
  return checked(value, value !== null && typeof value === "object" && !Array.isArray(value)
    && keys.every(key => Object.hasOwn(value, key)), "record");
}
function snapshot(value) {
  record(value, ["version", "next_id", "tasks"]);
  u32(value.version);
  u32(value.next_id);
  checked(value.tasks, Array.isArray(value.tasks), "array");
  for (let i = 0; i < value.tasks.length; i++) {
    const task = value.tasks[i];
    record(task, ["id", "completed", "title"]);
    u32(task.id);
    bool(task.completed);
    text(task.title);
  }
  return value;
}
function optionalSnapshot(value) {
  if (value === null) return null;
  try {
    return { value: snapshot(record(value, ["value"]).value) };
  } catch (error) {
    if (error instanceof TypeError) return null;
    throw error;
  }
}

export const dom_query = boundary((root, selector) => {
  return put((root === 0 ? document : element(root)).querySelector(selector));
}, [u32, text], u32);

export const dom_create = boundary((tag) => {
  return put(document.createElement(tag));
}, [text], u32);

export const dom_closest = boundary((id, selector) => {
  const target = eventProperty(id, Event.prototype, "target");
  return put(target instanceof Element ? target.closest(selector) : null);
}, [u32, text], u32);

export const dom_html = boundary((id, html) => {
  element(id).innerHTML = html;
}, [u32, text], unit);

export const dom_text = boundary((id, text) => {
  element(id).textContent = text;
}, [u32, text], unit);

export const dom_number_text = boundary((id, number) => {
  element(id).textContent = String(number);
}, [u32, u32], unit);

export const dom_append = boundary((id, child) => {
  element(id).append(element(child));
}, [u32, u32], unit);

export const dom_insert_before = boundary((id, child, next) => {
  element(id).insertBefore(element(child), element(next));
}, [u32, u32, u32], unit);

export const dom_first_child = boundary((id) => {
  return put(element(id).firstElementChild);
}, [u32], u32);

export const dom_next_sibling = boundary((id) => {
  return put(element(id).nextElementSibling);
}, [u32], u32);

export const dom_remove = boundary((id) => {
  element(id).remove();
}, [u32], unit);

export const dom_attribute = boundary((id, name, value) => {
  element(id).setAttribute(name, value);
}, [u32, text, text], unit);

export const dom_id = boundary((id, value) => {
  element(id).setAttribute("data-id", String(value));
}, [u32, u32], unit);

export const dom_get_id = boundary((id) => {
  return Number(element(id).getAttribute("data-id"));
}, [u32], u32);

export const dom_hidden = boundary((id, value) => {
  get(id, HTMLElement).hidden = value;
}, [u32, bool], unit);

export const dom_checked = boundary((id) => {
  return input(id).checked;
}, [u32], bool);

export const dom_set_checked = boundary((id, value) => {
  input(id).checked = value;
}, [u32, bool], unit);

export const dom_value = boundary((id) => {
  return input(id).value;
}, [u32], text);

export const dom_set_value = boundary((id, value) => {
  input(id).value = value;
}, [u32, text], unit);

export const dom_focus = boundary((id) => {
  get(id, HTMLElement).focus();
}, [u32], unit);

export const dom_key = boundary((id) => {
  return eventProperty(id, KeyboardEvent.prototype, "key");
}, [u32], text);

export const dom_prevent_default = boundary((id) => {
  Event.prototype.preventDefault.call(frame?.values.get(id));
}, [u32], unit);

export const dom_hash = boundary(() => {
  return window.location.hash;
}, [], text);

export const dom_text_eq = boundary((left, right) => {
  return left === right;
}, [text, text], bool);

export const dom_listen = boundary((id, kind, action) => {
  const { scope } = frame;
  const target = id === 0 ? window : element(id);
  const listener = scope.nextListener++;
  if (listener > 0xffffffff) throw new RangeError("DOM listener handle exhausted");
  const dispatch = event => scope.dispatch(action, event);
  target.addEventListener(kind, dispatch);
  scope.listeners.set(listener, () => target.removeEventListener(kind, dispatch));
  return listener;
}, [u32, text, u32], u32);

export const dom_unlisten = boundary((id) => {
  const { listeners } = frame.scope;
  listeners.get(id)?.();
  listeners.delete(id);
}, [u32], unit);

export const dom_read_json = boundary((key) => {
  try {
    const json = localStorage.getItem(key);
    return json === null ? null : { value: JSON.parse(json) };
  } catch {
    return null;
  }
}, [text], optionalSnapshot);

export const dom_write_json = boundary((key, value) => {
  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch {
    // Unavailable browser storage does not stop the application.
  }
}, [text, snapshot], unit);
