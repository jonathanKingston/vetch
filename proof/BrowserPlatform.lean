namespace BrowserPlatform

/-- The generated host supplies js-dom operations. Storage callbacks have a
    separate application-specific ABI. -/
inductive Operation where
  | generated
  | statements (params : List String) (source : String)

def render (name : String) (operation : Operation) : String :=
  match operation with
  | .generated => s!"generatedDom.{name}"
  | .statements params body => s!"({String.intercalate ", " params}) => " ++ "{\n" ++ body ++ "\n}"

-- Shared machinery for scoped handles and listener dispatch. Browser behavior
-- and the underlying JS implementation of this runtime are trusted by Lean.
def runtime := r#"let frame;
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

// A throwing member reports a DOMException to Rust as `{ err: { name } }`.
// Other errors, such as a stale or wrong-kind handle, still propagate.
function attemptDom(lift, operation, ...args) {
  try {
    return { ok: lift(operation(...args)) };
  } catch (error) {
    if (error instanceof DOMException) return { err: { name: error.name } };
    throw error;
  }
}

function invokeDomMethod(receiver, member, ...args) {
  return receiver[member](...args);
}

function writeDomProperty(receiver, member, value) {
  receiver[member] = value;
}

// Web IDL accessors perform native brand checks across browser realms.
function eventProperty(id, prototype, property) {
  const { get } = Object.getOwnPropertyDescriptor(prototype, property);
  return get.call(frame?.values.get(id));
}

// A Function handle names one Rust callback for the life of the application.
// Calling the native function queues the callback, which then runs with the
// application state and, for an event, a handle valid during that call.
// The handle keeps its kind, so a fetch callback, which takes a result, is
// never registered as a listener or timer, nor an event or timer callback as
// a fetch callback.
function hostFunction(handler, kind, native) {
  const { scope } = frame;
  let id = scope.functionIds.get(handler);
  if (id === undefined) {
    id = scope.nextFunction++;
    if (id > 0xffffffff) throw new RangeError("DOM function handle exhausted");
    scope.functionIds.set(handler, id);
    scope.functions.set(id, { kind, native: native(scope) });
  }
  return { raw: id };
}

// An event Function handle passed to setTimeout or requestAnimationFrame runs
// with no event; its callback then gets handle 0, the null handle, not undefined.
const eventFunction = handler => hostFunction(handler, "event", scope =>
  event => scope.dispatch((app, id = 0) => handler(app, { raw: id }), event));
const timerFunction = handler => hostFunction(handler, "timer", scope =>
  () => scope.dispatch(app => handler(app)));
// The native function takes the `{ ok }` or `{ err: { name } }` result that
// Rust receives as `Result<String, DomError>`. The Rust callback checks it.
const fetchFunction = handler => hostFunction(handler, "fetch", scope =>
  result => scope.dispatch(app => handler(app, result)));

function callback(id, ...kinds) {
  const entry = frame?.scope.functions.get(id);
  if (entry === undefined || !kinds.includes(entry.kind)) throw new TypeError("Invalid DOM function handle");
  return entry.native;
}

const eventTarget = id => id === 0 ? window : element(id);

// Build a Web IDL dictionary from js-dom member codes. `spec` lists members
// as `name:bool` or `name=value|value`. Code 0 leaves a member out, and code
// k selects the k-th value, with `false` before `true`.
function dictionary(spec, ...codes) {
  const members = spec.split(";");
  if (codes.length !== members.length) throw new TypeError("Invalid DOM dictionary");
  const result = {};
  members.forEach((member, i) => {
    const code = codes[i];
    const [name, values] = member.endsWith(":bool")
      ? [member.slice(0, -":bool".length), [false, true]]
      : [member.split("=")[0], member.split("=")[1].split("|")];
    if (code === 0) return;
    if (!(code <= values.length)) throw new TypeError(`Invalid DOM dictionary member ${name}`);
    result[name] = values[code - 1];
  });
  return result;
}

// A listener is the target, type, function and capture flag, as in the DOM.
// Stopping the application removes the listeners it still has.
const captures = options => typeof options === "object" ? options.capture === true : options === true;

function registerListener(id, type, listener, add, remove, options) {
  const target = eventTarget(id);
  const native = callback(listener, "event", "timer");
  target[add](type, native, options);
  frame.scope.listeners.push({ target, type, native, remove, capture: captures(options) });
}

function removeListener(id, type, listener, remove, options) {
  const target = eventTarget(id);
  const native = callback(listener, "event", "timer");
  target[remove](type, native, options);
  const capture = captures(options);
  const { scope } = frame;
  scope.listeners = scope.listeners.filter(entry => entry.target !== target
    || entry.type !== type || entry.native !== native || entry.capture !== capture);
}

// Stopping the application also cancels its pending timers and frames.
function schedule(id, set, clear, ...delay) {
  const native = callback(id, "event", "timer");
  const { timers } = frame.scope;
  const handle = window[set](() => {
    timers.delete(`${set}:${handle}`);
    native();
  }, ...delay);
  timers.set(`${set}:${handle}`, () => window[clear](handle));
  return handle;
}

function cancel(handle, set, clear) {
  window[clear](handle);
  frame.scope.timers.delete(`${set}:${handle}`);
}

// Fetch a resource and read its body as text, then call the Rust callback
// with the result. A rejection, such as a network TypeError or an
// AbortError, reaches Rust as its error name. Stopping the application
// aborts a pending request, and its callback never runs.
function fetchText(input, id, fetch, text) {
  const native = callback(id, "fetch");
  const { timers } = frame.scope;
  const controller = new AbortController();
  const key = {};
  timers.set(key, () => controller.abort());
  const settle = result => {
    if (timers.delete(key)) native(result);
  };
  let pending;
  try {
    pending = window[fetch](input, { signal: controller.signal });
  } catch (error) {
    pending = Promise.reject(error);
  }
  pending.then(response => response[text]()).then(
    body => settle({ ok: body }),
    error => settle({ err: { name: errorName(error) } }));
}

const errorName = error =>
  error !== null && typeof error === "object" && typeof error.name === "string"
    && error.name.isWellFormed() ? error.name : "Error";

// Event subinterfaces Rust may narrow an event handle to, each with an
// attribute whose native getter brand-checks the event. Unlike `instanceof`,
// the brand check also accepts events made in another browser realm.
// The interfaces are looked up on use, so this module still loads outside a browser.
const eventBrands = {
  KeyboardEvent: "key", MouseEvent: "button",
  InputEvent: "inputType", FocusEvent: "relatedTarget", SubmitEvent: "submitter",
};

function eventCast(id, name) {
  if (!Object.hasOwn(eventBrands, name)) throw new TypeError(`Unknown event interface ${name}`);
  const { prototype } = globalThis[name];
  const property = eventBrands[name];
  // A stale or non-event handle is a caller bug, not a failed narrowing.
  eventProperty(id, Event.prototype, "type");
  try {
    eventProperty(id, prototype, property);
    return id;
  } catch (error) {
    if (error instanceof TypeError) return 0;
    throw error;
  }
}

const capabilities = {
  documentRoot: () => document,
  windowRoot: () => window,
  queryRoot: id => id === 0 ? document : element(id),
  element,
  htmlElement: id => get(id, HTMLElement),
  inlineStyleElement: id => {
    const value = element(id);
    if (!(value instanceof HTMLElement || value instanceof SVGElement ||
          (typeof MathMLElement === "function" && value instanceof MathMLElement))) {
      throw new TypeError("Element does not support inline style");
    }
    return value;
  },
  input,
  tokenList: id => get(id, DOMTokenList),
  storage: id => get(id, Storage),
  nodeList: id => get(id, NodeList),
  htmlCollection: id => get(id, HTMLCollection),
  domRect: id => get(id, DOMRect),
  styleDeclaration: id => get(id, CSSStyleDeclaration),
  canvas: id => get(id, HTMLCanvasElement),
  context2d: id => get(id, CanvasRenderingContext2D),
  // getContext may return a WebGL or bitmap context; only a 2D one reaches Rust.
  putContext2d: value => put(value instanceof CanvasRenderingContext2D ? value : null),
  performance: id => get(id, Performance),
  consoleCall: (member, data) => console[member](data),
  stringMap: id => get(id, DOMStringMap),
  location: id => get(id, Location),
  // Only the map's own properties are data attributes, never its prototype's.
  stringMapCall: (special, map, name, value) => {
    if (special === "getter") return Object.hasOwn(map, name) ? map[name] : null;
    if (special === "setter") { map[name] = value; return; }
    delete map[name];
  },
  invoke: invokeDomMethod,
  read: (receiver, member) => receiver[member],
  write: writeDomProperty,
  put,
  // js-dom has no Node handle, so a collection item reaches Rust only as an Element.
  putElement: value => put(value instanceof Element ? value : null),
  stringify: value => String(value),
  number: value => Number(value),
  // ECMAScript ToInt32, as when a JavaScript number becomes a Wasm i32.
  int32: value => value | 0,
  optional: value => value === null ? null : { value },
  // Web IDL converts a value to boolean with ECMAScript ToBoolean.
  truthy: value => Boolean(value),
  same: value => value,
  ignore: () => undefined,
  attempt: attemptDom,
  eventClosest: (id, selector, targetMember, closestMember) => {
    const target = eventProperty(id, Event.prototype, targetMember);
    return target instanceof Element ? target[closestMember](selector) : null;
  },
  keyboardRead: (id, member) => eventProperty(id, KeyboardEvent.prototype, member),
  mouseRead: (id, member) => eventProperty(id, MouseEvent.prototype, member),
  eventHandleRead: (id, name, member) => {
    if (!Object.hasOwn(eventBrands, name)) throw new TypeError(`Unknown event interface ${name}`);
    return eventProperty(id, globalThis[name].prototype, member);
  },
  // Narrowing keeps the event's handle, so the narrowed view shares its scope.
  eventCast,
  eventRead: (id, member) => eventProperty(id, Event.prototype, member),
  eventElement: (id, member) => {
    const target = eventProperty(id, Event.prototype, member);
    return target instanceof Element ? target : null;
  },
  eventMethod: (id, member) => Event.prototype[member].call(frame?.values.get(id)),
  listen: registerListener,
  unlisten: removeListener,
  schedule,
  cancel,
  fetchText,
  dictionary,
};
const generatedDom = Object.create(null);
bindDom(name => capabilities[name], (name, operation) => { generatedDom[name] = operation; });

export function start(mount, unmount) {
  const pending = [];
  let busy = true;
  let stopped = false;
  let app;
  const scope = {
    listeners: [],
    timers: new Map(),
    functions: new Map(),
    functionIds: new Map(),
    nextFunction: 1,
    dispatch(run, event) {
      if (stopped) return;
      pending.push([run, event]);
      drain();
    },
  };

  function drain() {
    if (busy) return;
    busy = true;
    try {
      while (pending.length) {
        const [run, event] = pending.shift();
        scopeCall(scope, id => run(app, id), event);
      }
    } finally {
      pending.length = 0;
      busy = false;
    }
  }

  function dispose() {
    for (const { target, type, native, remove, capture } of scope.listeners) {
      target[remove](type, native, capture);
    }
    scope.listeners = [];
    for (const clear of scope.timers.values()) clear();
    scope.timers.clear();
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

"#

end BrowserPlatform
