// The kernel owns the state transitions and the scalar continuation.
// Start one operation per receiver and poll only on wake.
import { createSequence, createTask } from "./driver.mjs";

// A user promise can ignore abort forever. Disconnect both callbacks on
// cancellation so that even such a promise cannot keep a task alive.
function observe(promise, deliver, fail) {
  Promise.prototype.then.call(Promise.resolve(promise),
    (value) => deliver?.(value),
    (error) => fail?.(error),
  );
  return () => { deliver = fail = undefined; };
}

export function fromPromise(kernel, start, name = "controlled") {
  if (typeof start !== "function") throw new TypeError("Expected an operation");
  if (!kernel || typeof name !== "string" || !Object.hasOwn(kernel, `${name}_register`)) {
    throw new TypeError("Expected a receiver kernel");
  }
  return run(createTask(kernel, name), [start]);
}

export function fromSequence(kernel, firstStart, secondStart, name = "sequence") {
  if (typeof firstStart !== "function" || typeof secondStart !== "function") {
    throw new TypeError("Expected two operations");
  }
  return run(createSequence(kernel, name), [firstStart, secondStart]);
}

function run(task, starts) {
  const sequence = starts.length === 2;
  let index = -1;
  let controller;
  let resolve, reject;
  const result = new Promise((yes, no) => { resolve = yes; reject = no; });
  let disconnect;
  let settled = false;
  let driving = false;

  function drive(method, ...args) {
    driving = true;
    try {
      return method(...args);
    } finally {
      driving = false;
    }
  }

  function detach() {
    disconnect?.();
    disconnect = controller = undefined;
  }

  function fail(error, explicit = false) {
    if (settled) return false;
    // A callback inside poll/signal cannot cancel the borrowed frame. Let
    // the driver unwind first. Starting a host operation may still cancel.
    if (driving) throw new Error("Reentrant task operation");
    settled = true;
    const active = controller;
    detach();
    starts.length = 0;
    try {
      task.cancel();
    } catch (failure) {
      error = failure;
    }
    if (active) {
      // A failed start or a rejected Promise.all may leave a sibling
      // operation running. Abort the current receiver on every failure.
      // Preserve the original rejection, including an undefined reason.
      try {
        if (explicit && error === undefined) error = AbortSignal.abort().reason;
        active.abort(error);
      } catch (failure) {
        if (explicit) error = failure;
      }
    }
    reject(error);
    resolve = reject = undefined;
    return true;
  }

  // Poll after signal() returns. The caller may cancel even when a payload
  // has arrived but the queued wake has not yet run.
  function resume() {
    if (settled) return;
    try {
      const reply = drive(task.poll, waker);
      if (!reply.ready) {
        if (!starts.length) throw new Error("Expected a signalled receiver");
        startNext();
        return;
      }
      if (starts.length) throw new Error("Receiver completed before all operations started");
      settled = true;
      detach();
      resolve(reply.value);
      resolve = reject = undefined;
    } catch (error) {
      fail(error);
    }
  }
  const waker = { wakeByRef() { queueMicrotask(resume); } };

  function deliver(value) {
    try {
      const accepted = sequence ? drive(task.signal, index, value) : drive(task.signal, value);
      if (!accepted) throw new Error("Missing receiver registration");
    } catch (error) {
      fail(error);
    }
  }

  function startNext() {
    detach();
    controller = new AbortController();
    index++;
    const start = starts.shift();
    const stop = observe(start(controller.signal), deliver, fail);
    // A later start may cancel its own handle synchronously. Consume late
    // rejections in that case, without retaining the cancelled task.
    if (settled) stop();
    else disconnect = stop;
  }

  try {
    // Register before starting the host operation, including immediate
    // fulfillment. No promise, timer or response object enters Rust.
    if (drive(task.poll, waker).ready) throw new Error("Expected a pending receiver");
    startNext();
  } catch (error) {
    fail(error);
  }

  return Object.freeze({
    result,
    // A retained signal can retain its reason's lazy stack. Binding the
    // receiver and clearing both callbacks keeps the handle and result
    // out of that stack's reach.
    cancel: fail.bind(undefined, undefined, true),
    get phase() { return task.phase; },
    get lifecycle() { return task.lifecycle; },
  });
}

export function afterTimer(kernel, milliseconds, input, name = "controlled") {
  if (!Number.isInteger(milliseconds) || milliseconds < 0 || milliseconds > 0x7fff_ffff) {
    throw new RangeError("Expected a nonnegative timer delay up to 2147483647 ms");
  }
  return fromPromise(kernel, (signal) => new Promise((resolve, reject) => {
    // Promise resolution would otherwise assimilate a thenable payload
    // before the driver's u32 check can see it.
    if (!Number.isInteger(input) || input < 0 || input > 0xffff_ffff) {
      throw new RangeError("Expected a Rust u32");
    }
    const timer = setTimeout(() => {
      signal.removeEventListener("abort", cancel);
      resolve(input);
    }, milliseconds);
    function cancel() {
      clearTimeout(timer);
      reject(signal.reason);
    }
    signal.addEventListener("abort", cancel, { once: true });
  }), name);
}

export function fetchLength(kernel, url, name = "controlled") {
  return fromPromise(kernel, async (signal) => {
    // Normalize in the current realm before composing the request's own
    // signal with the operation. Passing only one would override the other.
    const request = new Request(url);
    const combined = AbortSignal.any([signal, request.signal]);
    if (combined.aborted) {
      // Request construction transfers the upload stream. Since fetch will
      // never take ownership, cancel it here. Its cleanup must neither delay
      // rejection nor replace the caller's reason.
      request.body?.cancel(combined.reason).catch(() => {});
      throw combined.reason;
    }
    // A data or blob URL has no network connection to abort. In Node 24,
    // aborting fetch between the local response and the first read can
    // throw outside its promise. Cancel the response stream instead.
    const local = request.url.startsWith("data:") || request.url.startsWith("blob:");
    const response = await fetch(request, { signal: local ? null : combined });
    if (!response.ok) {
      await response.body?.cancel();
      throw new Error(`HTTP ${response.status}`);
    }
    if (!local) return (await response.arrayBuffer()).byteLength;
    let length = 0;
    await response.body?.pipeTo(new WritableStream({
      write(chunk) { length += chunk.byteLength; },
    }), { signal: combined });
    combined.throwIfAborted();
    return length;
  }, name);
}
