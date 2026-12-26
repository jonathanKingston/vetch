// A caller drives each transition explicitly. Only the generated kernel
// decides when to return Ready or request a wake. No timer or scheduler
// can poll a passive Pending future behind the caller's back.
const POLL = 0, SIGNAL = 1, CANCEL = 2, SIGNAL_SECOND = 3;
const FRESH = 0, WAITING = 1, READY = 2, CANCELLED = 3, SIGNALLED = 4;
const WAITING_SECOND = 5, SIGNALLED_SECOND = 6;
const pending = Object.freeze({ ready: false });

function word(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffff_ffff) {
    throw new RangeError("Expected a Rust u32");
  }
  return value;
}

function binding(kernel, key) {
  const value = Object.hasOwn(kernel, key) && kernel[key];
  if (typeof value !== "function") throw new TypeError(`Missing kernel function ${key}`);
  return value;
}

function bindings(kernel, name) {
  if (!kernel || typeof name !== "string" || !/^[a-zA-Z_]\w*$/.test(name)) {
    throw new TypeError("Expected a task kernel and function name");
  }
  const step = binding(kernel, `${name}_step`);
  const wake = binding(kernel, `${name}_wake`);
  const register = Object.hasOwn(kernel, `${name}_register`)
    ? binding(kernel, `${name}_register`) : undefined;
  // A suspended unit kernel has no result function or input.
  const value = Object.hasOwn(kernel, name) ? binding(kernel, name) : undefined;
  return { step, wake, register, value, registration: null };
}

export function createTask(kernel, name, input) {
  const frame = bindings(kernel, name);
  const { register, value } = frame;
  // Test observers can ignore their argument. A binary continuation needs
  // two independently owned receivers and must use createSequence.
  if (value?.length > 1) throw new TypeError("Expected a unary task kernel");
  if (register) {
    if (!value || input !== undefined) throw new TypeError("Controlled task takes input at signal");
  } else if (value) {
    frame.input = word(input);
  } else if (input !== undefined) {
    throw new TypeError("Unit task takes no input");
  }
  return own(frame, false);
}

export function createSequence(kernel, name) {
  const frame = bindings(kernel, name);
  if (arguments.length !== 2 || !frame.register || frame.value?.length !== 2) {
    throw new TypeError("Expected a binary task kernel with two receivers");
  }
  return own(frame, true);
}

function own(frame, sequence) {
  let phase = FRESH;
  let busy = false;
  let frameDrops = 0, suspensionStarts = 0, suspensionDrops = 0;

  function dropChild() {
    if (suspensionStarts > suspensionDrops) suspensionDrops++;
  }

  function release(terminal) {
    dropChild();
    frame = null;
    phase = terminal;
    frameDrops++;
  }

  function advance(event, waker, payload) {
    if (busy) throw new Error("Reentrant task operation");
    if (!frame || event === undefined) {
      if (event === POLL) throw new Error("Cannot poll a terminal task");
      return false;
    }
    // Invalid caller data does not consume a live registration. An early,
    // duplicate or late signal has no recipient and ignores the payload.
    const delivering = frame.registration?.event === event;
    if (delivering) word(payload);
    busy = true;
    try {
      // Context borrows a waker for this poll. Only explicit registration
      // can extend its lifetime. A self-wake is synchronous.
      // A getter may reenter, so the guard is already active.
      const notify = waker?.wakeByRef;
      if (event === POLL && typeof notify !== "function") {
        throw new TypeError("Expected a wakeByRef callback");
      }
      // Invoke plain functions without exposing the owned frame as `this`.
      const { step, wake: requestsWake, register, value: finish } = frame;
      const next = step(phase, event);
      const wake = requestsWake(phase, event);
      if (typeof wake !== "boolean") throw new TypeError("Invalid kernel wake result");
      const retain = register ? register(phase, event) : false;
      // Check the kernel's registration against the lifetime of the
      // receiver being polled. Exactly one receiver can be waiting.
      const first = phase === FRESH || phase === WAITING;
      const second = sequence && (phase === SIGNALLED || phase === WAITING_SECOND);
      const waitingPoll = event === POLL && (first || second);
      if ((register && retain !== waitingPoll)
          || (retain && (next !== (first ? WAITING : WAITING_SECOND) || wake))) {
        throw new Error("Invalid waker registration");
      }
      if (event === CANCEL) {
        if (next !== CANCELLED || wake) throw new Error("Invalid cancellation");
        release(CANCELLED);
        return true;
      }
      if (event === SIGNAL || event === SIGNAL_SECOND) {
        if (!delivering) {
          if (next !== phase || wake) throw new Error("Invalid signal transition");
          return false;
        }
        if (next !== (event === SIGNAL ? SIGNALLED : SIGNALLED_SECOND) || !wake) {
          throw new Error("Invalid signal transition");
        }
        const registered = frame.registration;
        frame.registration = null;
        if (event === SIGNAL) frame.input = payload;
        else frame.second = payload;
        phase = next;
        Reflect.apply(registered.notify, registered.waker, []);
        return true;
      }
      if (next === READY) {
        if (wake || !finish || (register && phase !== (sequence ? SIGNALLED_SECOND : SIGNALLED))) {
          throw new Error("Invalid ready transition");
        }
        // The awaited child goes out of scope before its continuation.
        dropChild();
        const value = word(sequence ? finish(frame.input, frame.second) : finish(frame.input));
        release(READY);
        return Object.freeze({ ready: true, value });
      }
      if (register ? !retain : next !== WAITING) throw new Error("Invalid pending transition");
      if (retain) {
        // Transitioning between awaits releases the first receiver.
        // Only its copied u32 value survives the second registration.
        if (phase === SIGNALLED) dropChild();
        const signal = next === WAITING ? SIGNAL : SIGNAL_SECOND;
        frame.registration = { event: signal, waker, notify };
      }
      // A repeated poll reuses the same suspended child.
      if (suspensionStarts === suspensionDrops) suspensionStarts++;
      phase = next;
      if (wake) Reflect.apply(notify, waker, []);
      return pending;
    } catch (error) {
      // A throwing kernel or callback cannot leave a partly polled task
      // available for another attempt.
      if (frame) release(CANCELLED);
      throw error;
    } finally {
      busy = false;
    }
  }

  return Object.freeze({
    poll: (waker) => advance(POLL, waker),
    signal: sequence
      ? (index, payload) => advance(index === 0 ? SIGNAL : index === 1 ? SIGNAL_SECOND : undefined,
                                   undefined, payload)
      : (payload) => advance(SIGNAL, undefined, payload),
    cancel: () => advance(CANCEL),
    get phase() { return phase; },
    get lifecycle() {
      const counts = { frameDrops, suspensionStarts, suspensionDrops };
      // Both receivers belong to the frame from construction. Cancellation
      // also disposes any receiver that has never reached its first poll.
      if (sequence) counts.receiverDrops = frame ? suspensionDrops : 2;
      return Object.freeze(counts);
    },
  });
}
