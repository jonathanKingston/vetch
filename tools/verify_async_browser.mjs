// Drive the generated controlled future with real browser host operations.
import { readFile, readdir } from "node:fs/promises";
import { join } from "node:path";
import { createServer } from "node:http";
import { parseArgs } from "node:util";
import { waitForCompletion } from "./browser_completion.mjs";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: { demo: { type: "string" }, chrome: { type: "string" }, "chrome-no-sandbox": { type: "boolean" } },
});
if (![1, 2].includes(positionals.length) || !values.chrome || (values.demo && positionals.length !== 2)) {
  throw Error("usage: node tools/verify_async_browser.mjs controlled.mjs [sequence.mjs [--demo SITE]] --chrome PATH [--chrome-no-sandbox]");
}
const withSequence = positionals.length === 2;

// Sent as a module to Chromium. Keep all assertions in the page so failures,
// including late unhandled rejections, reach the same completion observer.
async function exercise(bytes, withSequence) {
  if (document.readyState !== "complete") {
    await new Promise(resolve => window.addEventListener("load", resolve, { once: true }));
  }
  const kernel = await import("./controlled.mjs");
  const { fromPromise, fromSequence, fetchLength, afterTimer } = await import("./browser.mjs");
  function check(ok, reason) {
    if (!ok) throw Error(reason);
  }
  function state(task, phase) {
    const { frameDrops, suspensionStarts, suspensionDrops } = task.lifecycle;
    const drops = phase === 2 || phase === 3 ? 1 : 0;
    check(Object.isFrozen(task) && task.result instanceof Promise, "invalid handle");
    check(task.phase === phase && suspensionStarts === 1 &&
          frameDrops === drops && suspensionDrops === drops, "wrong phase or drop count " + phase);
    if (drops) check(task.cancel() === false, "terminal task cancelled twice");
  }
  async function completed(task, expected) {
    state(task, 1);
    check(await task.result === expected, "wrong continuation value " + expected);
    state(task, 2);
  }
  async function rejected(task, matches) {
    const error = await task.result.then(() => null, reason => reason);
    check(matches(error), "unexpected rejection " + error);
    state(task, 3);
  }
  function cancel(task, phase = 1) {
    state(task, phase);
    check(task.cancel() === true, "failed to cancel");
    state(task, 3);
    return rejected(task, error => error?.name === "AbortError");
  }

  await completed(fromPromise(kernel, () => Promise.resolve(0xffffffff)), 0);
  const reason = Error("promise rejected");
  await rejected(fromPromise(kernel, () => Promise.reject(reason)), error => error === reason);
  // Deliver the signal, then cancel before the waker's queued poll.
  const signalled = fromPromise(kernel, () => Promise.resolve(7));
  await Promise.resolve();
  await cancel(signalled, 4);
  for (const outcome of ["resolve", "reject"]) {
    const late = Promise.withResolvers();
    let signal, aborts = 0;
    const task = fromPromise(kernel, s => {
      signal = s;
      s.addEventListener("abort", () => aborts++);
      return late.promise;
    });
    check(signal instanceof AbortSignal && !signal.aborted, "start must run immediately");
    await cancel(task);
    check(signal.aborted && aborts === 1, "start did not observe one abort");
    late[outcome](41);
    await new Promise(done => setTimeout(done, 0));
    state(task, 3);
  }

  // Observe native timer handles without advancing the clock or sleeping for
  // the cancelled delay. A task that merely ignores the callback must fail.
  const set = window.setTimeout, clear = window.clearTimeout;
  let handle, clears = 0, fired = 0;
  window.setTimeout = (fn, ...args) => {
    handle = set((...values) => { fired++; fn(...values); }, ...args);
    return handle;
  };
  window.clearTimeout = id => {
    if (id === handle) clears++;
    clear(id);
  };
  try {
    await completed(afterTimer(kernel, 1, 41), 42);
    check(fired === 1, "normal timer did not fire once");
    handle = undefined;
    clears = 0;
    await cancel(afterTimer(kernel, 60000, 7));
    check(handle !== undefined && clears === 1 && fired === 1, "cancel did not clear the timer once");
  } finally {
    window.setTimeout = set;
    window.clearTimeout = clear;
  }

  const localURL = URL.createObjectURL(new Blob(["清水"]));
  try {
    for (const source of ["data:text/plain,%E6%B8%85%E6%B0%B4", localURL]) {
      await completed(fetchLength(kernel, source), 7);
      const local = fetchLength(kernel, source);
      await Promise.resolve();
      await Promise.resolve();
      await cancel(local);
    }
  } finally {
    URL.revokeObjectURL(localURL);
  }
  await completed(fetchLength(kernel, "/unicode"), bytes + 1);
  await rejected(fetchLength(kernel, "/missing"), error => /404/.test(error?.message));
  const slow = fetchLength(kernel, "/slow");
  await fetch("/started");
  await cancel(slow);
  // The server confirms that the HTTP stream closed while this page is live.
  await fetch("/aborted");
  state(slow, 3);

  // A rejected peer in a fail-fast group must release a pending body
  // reader without requiring the caller to cancel a terminal handle.
  let shared;
  const group = fromPromise(kernel, async signal => {
    shared = signal;
    const response = await fetch("/group/slow", { signal });
    await Promise.all([response.arrayBuffer(), Promise.reject(reason)]);
    return 1;
  });
  await rejected(group, error => error === reason);
  check(shared.aborted && shared.reason === reason, "failed group left its reader active");
  await fetch("/group/aborted");

  // The caller's signal remains authoritative across realms. A pre-aborted
  // request must not reach the server, even with a second operation signal.
  const frame = document.body.appendChild(document.createElement("iframe"));
  try {
    const peer = frame.contentWindow;
    const source = new peer.AbortController();
    source.abort(reason);
    const request = new peer.Request(new URL("/never-sent", location.href), { signal: source.signal });
    check(!(request instanceof Request), "expected a cross-realm Request");
    await rejected(fetchLength(kernel, request), error => error === reason);
  } finally {
    frame.remove();
  }
  // Pre-abort must dispose the transferred upload without sending it.
  const disposed = Promise.withResolvers();
  let disposals = 0;
  const upload = new Request("/never-sent", {
    method: "POST", duplex: "half", signal: AbortSignal.abort(reason),
    body: new ReadableStream({
      cancel(cause) {
        disposals++;
        disposed.resolve(cause);
        return new Promise(() => {});
      },
    }),
  });
  await rejected(fetchLength(kernel, upload), error => error === reason);
  check(await disposed.promise === reason && disposals === 1, "incorrect upload disposal");

  const source = new AbortController();
  const request = new Request("/request/slow", { signal: source.signal });
  const reading = fetchLength(kernel, request);
  await fetch("/request/started");
  source.abort();
  await rejected(reading, error => error?.name === "AbortError");
  await fetch("/request/aborted");

  if (!withSequence) return;
  const sequence = await import("./sequence.mjs");
  // One successful fetch + timer, then cancel during each pending operation.
  for (const stop of [2, 1, 5]) {
    const pending = Promise.withResolvers();
    let first, second, received = false, fired = 0, cleared = 0;
    const task = fromSequence(sequence, async signal => {
      first = signal;
      const response = await fetch(stop === 1 ? "/sequence/slow" : "/sequence/data", { signal });
      check(response.ok, "sequence response failed");
      if (stop === 1) pending.resolve();
      const length = (await response.arrayBuffer()).byteLength;
      check(length === 32, "unexpected sequence payload");
      received = true;
      return length;
    }, signal => new Promise((resolve, reject) => {
      check(received && first !== signal, "timer started without a completed fetch");
      second = signal;
      const id = setTimeout(() => {
        signal.removeEventListener("abort", cancelTimer);
        fired++;
        resolve(10);
      }, stop === 5 ? 60000 : 1);
      function cancelTimer() {
        clearTimeout(id);
        cleared++;
        reject(signal.reason);
      }
      signal.addEventListener("abort", cancelTimer, { once: true });
      if (stop === 5) pending.resolve();
    }));
    check(task.phase === 1 && first && !second, "sequence did not start with fetch alone");
    if (stop === 2) {
      check(await task.result === 42 && task.phase === 2, "wrong fetch + timer result");
      check(!first.aborted && !second.aborted && fired === 1, "sequence aborted a successful operation");
    } else {
      // Observe a real pending operation without sleeping for the long timer.
      await Promise.race([pending.promise, task.result]);
      check(task.phase === stop && task.cancel(), "failed to cancel active sequence stage");
      const error = await task.result.then(() => null, cause => cause);
      const active = stop === 1 ? first : second;
      check(error?.name === "AbortError" && error === active.reason, "wrong receiver aborted");
      check(task.phase === 3 && fired === 0, "cancelled sequence resumed");
      if (stop === 1) {
        check(!second && !received, "timer started after cancelled fetch");
        check((await fetch("/sequence/aborted")).ok, "sequence HTTP stream did not close");
      } else {
        check(!first.aborted && cleared === 1, "timer cancellation affected the wrong operation");
      }
    }
    const counts = task.lifecycle;
    const starts = stop === 1 ? 1 : 2;
    check(counts.suspensionStarts === starts && counts.suspensionDrops === starts
          && counts.receiverDrops === 2 && counts.frameDrops === 1 && !task.cancel(),
          "incorrect sequence disposal");
  }
}

// Exercise the same page and controls a developer serves, including a second
// timer after cancellation. The host checks above still observe stream close.
async function exerciseDemo(bytes) {
  const frame = document.createElement("iframe");
  await new Promise(resolve => {
    frame.onload = resolve;
    frame.src = "/demo/index.html";
    document.body.append(frame);
  });
  const doc = frame.contentDocument;
  const start = doc.querySelector("#start"), cancel = doc.querySelector("#cancel");
  function row(id, ...expected) {
    const cells = Array.from(doc.getElementById(id).cells).slice(1);
    if (cells.length !== expected.length || cells.some((cell, i) => cell.textContent !== String(expected[i]))) {
      throw Error("Unexpected demo row " + id + " " + cells.map(cell => cell.textContent));
    }
  }
  async function idle() {
    while (start.disabled) {
      if (doc.querySelector("#status").textContent.includes("failed")) throw Error("Demo failed");
      await new Promise(resolve => setTimeout(resolve, 10));
    }
    if (!cancel.disabled) throw Error("Stale timer cancellation");
  }
  await idle();
  row("promise", 42, 1, 1, 1);
  row("fetch", bytes + 1, 1, 1, 1);
  row("short", 7, 1, 1, 1);
  row("pair", 42, 2, 2, 1);
  for (let attempt = 0; attempt < 2; attempt++) {
    start.click();
    row("long", "Waiting", 0, 0, 0);
    if (!start.disabled || cancel.disabled) throw Error("Incorrect timer controls");
    cancel.click();
    await idle();
    row("long", "Cancelled", 0, 1, 1);
  }
  frame.remove();
}

const modules = new Map([["/controlled.mjs", await readFile(positionals[0])]]);
if (withSequence) modules.set("/sequence.mjs", await readFile(positionals[1]));
for (const file of ["browser.mjs", "driver.mjs"]) {
  modules.set("/" + file, await readFile(new URL("../examples/async-proof-spike/" + file, import.meta.url)));
}
const demo = new Map();
if (values.demo) {
  const files = ["browser.mjs", "controlled.mjs", "demo.mjs", "driver.mjs", "index.html", "message.txt", "sequence.mjs"];
  const actual = (await readdir(values.demo)).sort();
  if (JSON.stringify(actual) !== JSON.stringify(files)) throw Error("Unexpected demo files");
  for (const name of files) {
    const data = await readFile(join(values.demo, name));
    const expected = modules.get("/" + name);
    if (expected && !data.equals(expected)) throw Error("Stale demo file " + name);
    demo.set("/demo/" + name, data);
  }
}
const unicode = "café e\u0301 🦊";
const page = `<!doctype html><meta charset="utf-8"><p id="result">WAITING</p>
<script type="module">
const status = document.querySelector("#result");
try {
  await (${exercise})(${Buffer.byteLength(unicode)}, ${withSequence});
  if (${Boolean(values.demo)}) await (${exerciseDemo})(${demo.get("/demo/message.txt")?.length});
  status.textContent = "ASYNC BROWSER PASS";
} catch (error) {
  status.textContent = "FAIL " + String(error);
}
</script>`;
const started = Promise.withResolvers(), aborted = Promise.withResolvers();
const requestStarted = Promise.withResolvers(), requestAborted = Promise.withResolvers();
const sequenceAborted = Promise.withResolvers(), groupAborted = Promise.withResolvers();
const requests = new Set();
const server = createServer((req, res) => {
  const path = new URL(req.url, "http://127.0.0.1").pathname;
  requests.add(path);
  res.setHeader("Cache-Control", "no-store");
  if (path === "/") return res.writeHead(200, { "Content-Type": "text/html" }).end(page);
  if (modules.has(path)) return res.writeHead(200, { "Content-Type": "text/javascript" }).end(modules.get(path));
  if (demo.has(path)) {
    const type = path.endsWith(".html") ? "text/html" : path.endsWith(".mjs") ? "text/javascript" : "text/plain";
    return res.writeHead(200, { "Content-Type": type }).end(demo.get(path));
  }
  if (path === "/unicode") return res.end(unicode);
  if (path === "/sequence/data") return res.end("x".repeat(32));
  if (path === "/sequence/slow") {
    res.once("close", () => sequenceAborted.resolve());
    res.write("partial sequence body");
    return;
  }
  if (path === "/sequence/aborted") return sequenceAborted.promise.then(() => res.end());
  if (path === "/slow") {
    res.once("close", () => aborted.resolve());
    res.write("partial body");
    return started.resolve();
  }
  if (path === "/started") return started.promise.then(() => res.end());
  if (path === "/aborted") return aborted.promise.then(() => res.end());
  if (path === "/group/slow") {
    res.once("close", () => groupAborted.resolve());
    res.write("partial grouped body");
    return;
  }
  if (path === "/group/aborted") return groupAborted.promise.then(() => res.end());
  if (path === "/request/slow") {
    res.once("close", () => requestAborted.resolve());
    res.write("partial request body");
    return requestStarted.resolve();
  }
  if (path === "/request/started") return requestStarted.promise.then(() => res.end());
  if (path === "/request/aborted") return requestAborted.promise.then(() => res.end());
  res.writeHead(404).end("missing");
});
await new Promise((resolve, reject) => server.once("error", reject).listen(0, "127.0.0.1", resolve));
try {
  const { evidence } = await waitForCompletion({
    chrome: values.chrome,
    noSandbox: values["chrome-no-sandbox"],
    url: `http://127.0.0.1:${server.address().port}/`,
    pending: "WAITING",
    expected: "ASYNC BROWSER PASS",
  });
  if (requests.has("/never-sent")) throw Error("Pre-aborted request reached the server");
  const required = [
    "/unicode", "/missing", "/slow", "/request/slow", "/request/aborted", "/group/slow", "/group/aborted",
  ];
  if (withSequence) required.push("/sequence/data", "/sequence/slow", "/sequence/aborted");
  required.push(...demo.keys());
  for (const path of required) {
    if (!requests.has(path)) throw Error("Missing browser request " + path);
  }
  console.log("Async promises, timers, fetch and cancellation passed in Chromium. Evidence at " + evidence);
} finally {
  server.close();
  server.closeAllConnections();
}
