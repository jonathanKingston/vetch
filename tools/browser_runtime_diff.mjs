// Differential test: the scope runtime in the generated dom-checked.mjs (with
// the real generated dom-idl.mjs beside it) against BrowserRuntime.lean.
//
// Each case is an application (a js-dom script per Rust callback) and a list of
// host steps (events, timer firings, stop). Node runs the real `start` on a
// stub DOM, and Lean runs `runCase`; their logs and final host listeners and
// timers must agree.
//
// Usage: node tools/browser_runtime_diff.mjs <dir with dom-checked.mjs and dom-idl.mjs> [count] [seed]
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import path from "node:path";
import { pathToFileURL } from "node:url";

const [dir, countArg = "400", seedArg = "1"] = process.argv.slice(2);
if (!dir) throw new Error("usage: browser_runtime_diff.mjs <dir> [count] [seed]");
const modulePath = path.resolve(dir, "dom-checked.mjs");

// ---- A stub DOM with the rules the Lean host model has. ----

class Panic extends Error {}
class Budget extends Error {}

let host;

class EventTarget {
  addEventListener(type, fn, options) {
    const capture = captureOf(options);
    if (host.regs.some(r => r.target === this && r.type === type && r.fn === fn && r.capture === capture)) return;
    host.regs.push({ target: this, type, fn, capture });
  }
  removeEventListener(type, fn, options) {
    const capture = captureOf(options);
    host.regs = host.regs.filter(r => !(r.target === this && r.type === type && r.fn === fn && r.capture === capture));
  }
}
const captureOf = options => typeof options === "object" && options !== null ? Boolean(options.capture) : Boolean(options);

// fetch: the host settles each request when the test says, and an abort
// drops it and rejects with an AbortError, as the browser does.
function hostFetch(_input, { signal }) {
  return new Promise((resolve, reject) => {
    const entry = { id: host.nextFetch++, resolve, reject };
    host.fetches.push(entry);
    signal.addEventListener("abort", () => {
      host.fetches = host.fetches.filter(f => f !== entry);
      reject(new DOMException("aborted", "AbortError"));
    });
  });
}

class Window extends EventTarget {
  fetch(input, init) { return hostFetch(input, init); }
  setTimeout(fn) { return addTimer(false, fn); }
  clearTimeout(handle) { clearTimer(false, handle); }
  requestAnimationFrame(fn) { return addTimer(true, fn); }
  cancelAnimationFrame(handle) { clearTimer(true, handle); }
}
function addTimer(raf, fn) {
  const handle = host.nextTimer++;
  host.timers.push({ raf, handle, fn });
  return handle;
}
function clearTimer(raf, handle) {
  host.timers = host.timers.filter(t => !(t.raf === raf && t.handle === handle));
}

class Node extends EventTarget {}
class Element extends Node {
  constructor() {
    super();
    this.id = host.nextObj++;
    host.elements.set(this.id, this);
  }
}
class HTMLElement extends Element {
  focus() { fire(this, "focus", false); }
}
class HTMLInputElement extends HTMLElement {}
class Event {
  constructor(type) {
    this.type = type;
    this.id = host.nextObj++;
  }
}
class DOMException extends Error {
  constructor(message, name) {
    super(message);
    this.name = name;
  }
}

// Dispatch at one target: captures first, each in registration order, skipping
// a listener removed during the dispatch. The browser reports an exception from
// a listener and goes on.
function fire(target, type, report) {
  const event = new Event(type);
  if (!target) return;
  const here = host.regs.filter(r => r.target === target && r.type === type);
  for (const r of [...here.filter(r => r.capture), ...here.filter(r => !r.capture)]) {
    if (!host.regs.includes(r)) continue;
    if (report) {
      try {
        r.fn.call(target, event);
      } catch (error) {
        log(["error", errorName(error)]);
      }
    } else {
      r.fn.call(target, event);
    }
  }
}

function errorName(error) {
  if (error instanceof Panic) return "panic";
  if (error instanceof Budget) return "budget";
  if (error instanceof RangeError) return "RangeError";
  if (error instanceof TypeError) return "TypeError";
  throw error;
}

const document = { createElement: () => new HTMLElement() };
Object.assign(globalThis, {
  Node, Element, HTMLElement, HTMLInputElement, Event, DOMException, document,
  DOMTokenList: class {}, Storage: class {}, NodeList: class {}, HTMLCollection: class {}, DOMRect: class {},
});

function log(entry) { host.log.push(entry); }

// ---- The application: Rust callbacks as scripts of js-dom calls. ----

function makeApp(dom, testCase) {
  const handlers = new Map();
  const callbackFor = new Map();
  for (const [[index, kind], script] of testCase.handlers) handlers.set(`${index}:${kind}`, script);
  function callbackOf(index, kind) {
    const key = `${index}:${kind}`;
    if (!callbackFor.has(key)) {
      const run = (raw) => {
        if (host.budget === 0) throw new Budget("budget");
        host.budget--;
        log(raw === "none" ? ["run", [index, kind]]
          : raw === undefined ? ["run", [index, kind], "undefined"] : ["run", [index, kind], raw]);
        exec(handlers.get(key) ?? []);
      };
      callbackFor.set(key, kind === "timer" ? function (_app) { run("none"); }
        : kind === "event" ? function (_app, handle) { run(handle.raw); }
        : function (_app, result) {
          run(result === undefined ? undefined
            : "ok" in result ? { ok: result.ok } : { err: result.err.name });
        });
    }
    return callbackFor.get(key);
  }
  const code = flag => flag ? 2 : 1;
  function create() {
    const handle = dom.dom_create("div").ok;
    log(["val", handle]);
    return handle;
  }
  function focus(handle) {
    dom.dom_focus(handle);
    log(["unit"]);
  }
  function listen(handle, type, f, capture) {
    dom.dom_add_event_listener_with_options(handle, type, f, code(capture), 0, 0);
    log(["unit"]);
  }
  function exec(script) {
    for (const act of script) {
      const [tag] = act;
      if (tag === "create") create();
      else if (tag === "focus") focus(act[1]);
      else if (tag === "createFocus") focus(create());
      else if (tag === "createListen") listen(create(), act[1], act[2], act[3]);
      else if (tag === "fn") {
        const [index, kind] = act[1];
        const make = { event: dom.dom_event_function, timer: dom.dom_timer_function, fetch: dom.dom_fetch_function }[kind];
        const f = make(callbackOf(index, kind));
        log(["val", f.raw]);
      } else if (tag === "listen") listen(act[1], act[2], act[3], act[4]); else if (tag === "unlisten") {
        dom.dom_remove_event_listener_with_options(act[1], act[2], act[3], code(act[4]));
        log(["unit"]);
      } else if (tag === "schedule") {
        const r = act[2] ? dom.dom_request_animation_frame(act[1]) : dom.dom_set_timeout(act[1], 0);
        log(["val", r.ok]);
      } else if (tag === "cancel") {
        if (act[2]) dom.dom_cancel_animation_frame(act[1]); else dom.dom_clear_timeout(act[1]);
        log(["unit"]);
      } else if (tag === "fetchText") {
        dom.dom_fetch_text("https://example.test/", act[1]);
        log(["unit"]);
      } else if (tag === "panic") throw new Panic("panic");
      else throw new Error(`unknown act ${tag}`);
    }
  }
  const mount = () => { log(["mount"]); exec(testCase.mount); return {}; };
  const unmount = _app => { log(["unmount"]); exec(testCase.unmount); };
  return { mount, unmount };
}

// A panic in a fetch callback rejects a promise nobody handles; the browser
// reports it, as it reports an exception from a listener.
process.on("unhandledRejection", error => log(["error", errorName(error)]));

let instance = 0;
async function runJs(testCase) {
  host = { regs: [], timers: [], nextTimer: 1, nextObj: 1, fetches: [], nextFetch: 1, elements: new Map(), log: [],
    budget: testCase.budget };
  globalThis.window = new Window();
  // A fresh module instance, so its handle counter starts at 1 as in the model.
  const dom = await import(`${pathToFileURL(modulePath).href}?case=${instance++}`);
  const { mount, unmount } = makeApp(dom, testCase);
  let stop;
  try {
    stop = dom.start(mount, unmount);
  } catch (error) {
    log(["error", errorName(error)]);
  }
  for (const step of testCase.steps) {
    if (step[0] === "event") fire(step[1] === 0 ? window : host.elements.get(step[1]), step[2], true);
    else if (step[0] === "timer") {
      const t = host.timers[step[1]];
      if (t === undefined) continue;
      host.timers.splice(step[1], 1);
      try {
        t.fn(t.raf ? 0 : undefined);
      } catch (error) {
        log(["error", errorName(error)]);
      }
    } else if (step[0] === "settle") {
      const f = host.fetches[step[1]];
      if (f === undefined) continue;
      host.fetches.splice(step[1], 1);
      if (step[2]) f.resolve({ text: () => Promise.resolve("body") });
      else f.reject(new TypeError("Failed to fetch"));
      // Let the promise chain settle and an unhandled rejection be reported.
      await new Promise(resolve => setImmediate(resolve));
    } else if (step[0] === "stop") {
      if (!stop) continue;
      try {
        stop();
      } catch (error) {
        log(["error", errorName(error)]);
      }
    }
  }
  return {
    listeners: host.regs.map(r => [r.target instanceof Window ? "window" : `el${r.target.id}`, r.type, r.capture]),
    log: host.log,
    timers: host.timers.map(t => [t.raf, t.handle]),
    fetches: host.fetches.map(f => f.id),
  };
}

// ---- Cases. ----

function rng(seed) {
  let x = seed >>> 0 || 1;
  return () => {
    x ^= x << 13; x >>>= 0;
    x ^= x >>> 17;
    x ^= x << 5; x >>>= 0;
    return x / 4294967296;
  };
}

const curated = [
  // An event Function handle scheduled as a timer gets handle 0.
  { mount: [["fn", [0, "event"]], ["schedule", 1, false]], unmount: [], handlers: [], steps: [["timer", 0]], budget: 4 },
  // A callback queued during mount that panics.
  { mount: [["create"], ["fn", [0, "event"]], ["listen", 1, "focus", 1, false], ["focus", 1]], unmount: [],
    handlers: [[[0, "event"], [["panic"]]]], steps: [["stop"]], budget: 4 },
  // A panic drops the rest of the queue.
  { mount: [["create"], ["fn", [0, "event"]], ["fn", [1, "event"]], ["listen", 1, "click", 1, false],
      ["listen", 1, "focus", 2, false], ["listen", 1, "focus", 2, true]], unmount: [],
    handlers: [[[0, "event"], [["focus", 1], ["focus", 1], ["panic"]]], [[1, "event"], [["create"]]]],
    steps: [["event", 1, "click"], ["event", 1, "focus"]], budget: 8 },
  // A listener removed by an earlier listener of the same dispatch.
  { mount: [["create"], ["fn", [0, "event"]], ["fn", [1, "event"]], ["listen", 1, "click", 1, false],
      ["listen", 1, "click", 2, false]], unmount: [],
    handlers: [[[0, "event"], [["unlisten", 1, "click", 2, false]]], [[1, "event"], []]],
    steps: [["event", 1, "click"], ["event", 1, "click"]], budget: 8 },
  // Unmount registers more; stop removes everything.
  { mount: [["fn", [0, "timer"]], ["schedule", 1, true], ["fn", [1, "event"]], ["listen", 0, "click", 2, true]],
    unmount: [["schedule", 1, false], ["listen", 0, "focus", 2, false], ["panic"]],
    handlers: [], steps: [["stop"], ["event", 0, "click"], ["timer", 0], ["stop"]], budget: 4 },
  // A stale handle from an earlier callback.
  { mount: [["fn", [0, "event"]], ["listen", 0, "click", 1, false]], unmount: [],
    handlers: [[[0, "event"], [["create"], ["focus", 1], ["focus", 2]]]],
    steps: [["event", 0, "click"], ["event", 0, "click"]], budget: 4 },
  // A listener that unmount triggers does not run: the app is already stopped.
  { mount: [["fn", [0, "event"]]], unmount: [["createListen", "focus", 1, false], ["focus", 1]],
    handlers: [[[0, "event"], [["create"]]]], steps: [["stop"]], budget: 4 },
  // Two callbacks queued by one focus run in order.
  { mount: [["fn", [0, "event"]], ["fn", [1, "event"]], ["createListen", "focus", 1, false],
      ["listen", 1, "focus", 2, false], ["focus", 1]], unmount: [],
    handlers: [[[0, "event"], [["create"]]], [[1, "event"], [["create"], ["create"]]]], steps: [], budget: 4 },
  // Removing the capture listener keeps the other one, and stop removes that.
  { mount: [["fn", [0, "event"]], ["listen", 0, "click", 1, false], ["listen", 0, "click", 1, true],
      ["unlisten", 0, "click", 1, true]], unmount: [], handlers: [], steps: [["event", 0, "click"], ["stop"]], budget: 4 },
  // A panic drops the callbacks it queued.
  { mount: [["fn", [0, "event"]], ["fn", [1, "event"]], ["listen", 0, "click", 1, false]], unmount: [],
    handlers: [[[0, "event"], [["createListen", "focus", 2, false], ["focus", 2], ["focus", 2], ["panic"]]],
      [[1, "event"], [["create"]]]],
    steps: [["event", 0, "click"], ["event", 0, "click"]], budget: 10 },
  // A fetch settles once; one pending at stop is aborted and never calls back.
  { mount: [["fn", [0, "fetch"]], ["fetchText", 1], ["fetchText", 1]], unmount: [],
    handlers: [[[0, "fetch"], [["create"]]]],
    steps: [["settle", 0, true], ["stop"], ["settle", 0, false]], budget: 4 },
  // A failed fetch, and a fetch callback that panics.
  { mount: [["fn", [0, "fetch"]], ["fetchText", 1], ["fetchText", 1]], unmount: [],
    handlers: [[[0, "fetch"], [["panic"]]]], steps: [["settle", 1, false], ["settle", 0, true]], budget: 4 },
  // An event or timer handle is no fetch callback.
  { mount: [["fn", [0, "event"]], ["fetchText", 1]], unmount: [], handlers: [], steps: [], budget: 2 },
  // A fetch Function handle is no listener or timer.
  { mount: [["fn", [0, "fetch"]], ["listen", 0, "click", 1, false]], unmount: [], handlers: [], steps: [], budget: 2 },
  { mount: [["fn", [0, "fetch"]], ["schedule", 1, true]], unmount: [], handlers: [], steps: [], budget: 2 },
  // A Function id from no callback, and cancelling a timer the app does not own.
  { mount: [["listen", 0, "click", 7, false]], unmount: [], handlers: [], steps: [], budget: 2 },
  { mount: [["cancel", 1, false], ["cancel", 3, true]], unmount: [], handlers: [], steps: [], budget: 2 },
];

const types = ["click", "focus"];
const kinds = ["event", "timer", "fetch"];
function randomCase(next) {
  const pick = n => Math.floor(next() * n);
  const act = () => {
    switch (pick(13)) {
      case 10: return ["createFocus"];
      case 11: case 12: return ["createListen", types[pick(2)], 1 + pick(4), next() < 0.3];
      case 0: return ["create"];
      case 1: return ["focus", pick(6)];
      case 2: case 3: return ["fn", [pick(3), kinds[pick(3)]]];
      case 4: case 5: return ["listen", next() < 0.6 ? 0 : pick(4), types[pick(2)], 1 + pick(4), next() < 0.3];
      case 6: return ["unlisten", next() < 0.6 ? 0 : pick(4), types[pick(2)], 1 + pick(4), next() < 0.3];
      case 7: return ["schedule", 1 + pick(4), next() < 0.5];
      case 8: return next() < 0.5 ? ["cancel", pick(4), next() < 0.5] : ["fetchText", 1 + pick(5)];
      default: return next() < 0.2 ? ["panic"] : ["create"];
    }
  };
  const script = max => Array.from({ length: pick(max + 1) }, act);
  const handlers = [];
  for (let i = 0; i < 3; i++) for (const kind of kinds) handlers.push([[i, kind], script(3)]);
  const steps = Array.from({ length: pick(12) }, () => {
    const r = pick(10);
    if (r < 5) return ["event", next() < 0.5 ? 0 : pick(12), types[pick(2)]];
    if (r < 7) return ["timer", pick(3)];
    if (r < 9) return ["settle", pick(3), next() < 0.6];
    return ["stop"];
  });
  const setup = next() < 0.7
    ? [["listen", 0, "click", 1, false], ["listen", 0, "focus", 2, next() < 0.5], ["schedule", 3, next() < 0.5],
       ["fetchText", 5]]
    : [];
  return { mount: [["fn", [0, "event"]], ["fn", [1, "event"]], ["fn", [2, "timer"]], ["fn", [1, "timer"]],
    ["fn", [0, "fetch"]], ...setup, ...script(4)], unmount: script(3), handlers, steps, budget: 2 + pick(8) };
}

const count = Number(countArg);
const next = rng(Number(seedArg));
const cases = [...curated, ...Array.from({ length: count }, () => randomCase(next))];

const lean = spawnSync("lean", ["--run", "proof/BrowserRuntime.lean"], {
  input: cases.map(c => JSON.stringify(c)).join("\n") + "\n",
  encoding: "utf8",
  maxBuffer: 1 << 28,
});
if (lean.error) throw lean.error;
if (lean.status !== 0) throw new Error(`lean failed: ${lean.stderr}`);
const answers = lean.stdout.trim().split("\n").map(line => JSON.parse(line));
assert.equal(answers.length, cases.length);

let runs = 0;
let errors = 0;
for (const [i, testCase] of cases.entries()) {
  const got = await runJs(testCase);
  const want = answers[i];
  if (want.error) throw new Error(`Lean rejected case ${i}: ${want.error}`);
  try {
    assert.deepEqual(got, want);
  } catch (error) {
    console.error(`Case ${i}: ${JSON.stringify(testCase)}`);
    console.error(`Node: ${JSON.stringify(got)}`);
    console.error(`Lean: ${JSON.stringify(want)}`);
    if (error instanceof assert.AssertionError) console.error("RUNTIME_MODEL_MISMATCH");
    throw error;
  }
  runs += got.log.filter(e => e[0] === "run").length;
  errors += got.log.filter(e => e[0] === "error").length;
}
console.log(`Runtime agrees with the Lean model on ${cases.length} cases (${runs} callback runs, ${errors} reported errors).`);
