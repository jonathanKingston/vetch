function $panic() { throw new Error("Rust panic"); }
function $index(a, n) {
  if (!Number.isSafeInteger(n) || n < 0 || n >= a.length) $panic();
  return n;
}

// Represent &mut scalar elements by their location, including the captured
// position in ArrayBuilder. Reborrows preserve the original location.
class $Slot {
  constructor(array, i) { this.array = array; this.i = i; }
  get value() { return this.array[this.i]; }
  set value(x) { this.array[this.i] = x; }
}
function $slot(a, i) { return new $Slot(a, $index(a, i)); }
// Rust slices have a fixed extent. Yield a fresh location on every step
// so retaining an earlier &mut never redirects writes to the next slot.
class $Slots {
  constructor(a) { this.a = a; this.i = 0; }
  [Symbol.iterator]() { return this; }
  next() {
    if (this.i >= this.a.length) return {done: true};
    return {done: false, value: new $Slot(this.a, this.i++)};
  }
}
function $mut(a) { return new $Slots(a); }
class $Enumerate {
  constructor(items) { this.items = items[Symbol.iterator](); this.i = 0; }
  [Symbol.iterator]() { return this; }
  next() {
    const step = this.items.next();
    return step.done ? step : {done: false, value: [this.i++, step.value]};
  }
}
function $enumerate(items) { return new $Enumerate(items); }
function $each(items, state, call) {
  if (items instanceof $Enumerate && items.items instanceof $Slots) {
    const slots = items.items;
    while (slots.i < slots.a.length) {
      const item = new $Slot(slots.a, slots.i++);
      call(state, [[items.i++, item]]);
    }
    return [];
  }
  for (const item of items) call(state, [item]);
  return [];
}
function $whole(a, n) {
  if (n !== a.length) $panic();
  return a;
}
function $initialized(array) {
  for (let i = 0; i < array.length; ++i) {
    if (!Object.hasOwn(array, i) || !Number.isInteger(array[i]) ||
        array[i] < 0 || array[i] > 255) $panic();
  }
  return Uint8Array.from(array);
}
function $safe(x) {
  if (!Number.isSafeInteger(x) || x < 0) $panic();
  return x;
}

function $u64(x) {
  if (x < 0n || x > 0xffffffffffffffffn) $panic();
  return x;
}
function $shift(n, width) {
  if (n < 0 || n >= width) $panic();
  return n;
}
function $range(bytes, start, end) {
  if (start < 0 || start > end || end > bytes.length) $panic();
  return bytes.subarray(start, end);
}
// A flat byte slice cast to a block pointer becomes a list of views.
// A subsequent representation-preserving block cast keeps the same views.
function $blocks(bytes, n, stride) {
  if (stride <= 0 || n < 0) $panic();
  if (Array.isArray(bytes)) {
    if (n !== bytes.length || bytes.some(b => !(b instanceof Uint8Array) || b.length !== stride)) $panic();
    return bytes;
  }
  if (n * stride > bytes.length) $panic();
  return Array.from({length: n}, (_, i) => bytes.subarray(i * stride, (i + 1) * stride));
}
function $copy(dest, src) {
  if (dest.length !== src.length) $panic();
  dest.set(src);
  return [];
}
class $Chunks {
  constructor(bytes, n) {
    if (n <= 0) $panic();
    this.bytes = bytes;
    this.n = n;
    this.i = 0;
  }
  [Symbol.iterator]() { return this; }
  next() {
    const start = this.i;
    const end = start + this.n;
    if (end > this.bytes.length) return {done: true};
    this.i = end;
    return {done: false, value: this.bytes.subarray(start, end)};
  }
}
function $chunks(bytes, n) { return new $Chunks(bytes, n); }

class $Zip {
  constructor(left, right) {
    this.left = left[Symbol.iterator]();
    this.right = right[Symbol.iterator]();
    this.done = false;
  }
  [Symbol.iterator]() { return this; }
  next() {
    if (!this.done) {
      const a = this.left.next();
      if (!a.done) {
        const b = this.right.next();
        if (!b.done) return {done: false, value: [a.value, b.value]};
      }
      this.done = true;
    }
    return {done: true};
  }
}
function $zip(left, right) { return new $Zip(left, right); }
function $next(it) {
  const x = it.next();
  return x.done ? {tag: 0} : {tag: 1, 0: x.value};
}
function $loadBE(bytes, j) {
  return ((bytes[j] << 24) | (bytes[j+1] << 16) | (bytes[j+2] << 8) | bytes[j+3]) >>> 0;
}
// Drain complete pairs from a zip whose only Some action is a checked
// big-endian load and store. Let normal next() handle exhaustion (including
// a final left advance when the right side runs out) and all other shapes.
function $drainBE(it) {
  if (!(it instanceof $Zip) || it.done) return;
  const left = it.left, right = it.right;
  if (!(left instanceof $Slots) || !(right instanceof $Chunks) || right.n !== 4) return;
  const words = left.a, bytes = right.bytes;
  let i = left.i, j = right.i;
  while (i < words.length && j + 4 <= bytes.length) {
    words[i++] = $loadBE(bytes, j);
    j += 4;
  }
  left.i = i;
  right.i = j;
}
function $readBE(bytes) {
  if (bytes.length !== 4) $panic();
  return $loadBE(bytes, 0);
}
function $tryArray(a, n) {
  return a.length === n ? {tag: 0, 0: a.slice()} : {tag: 1};
}
function $unwrap(x) {
  if (x.tag !== 0) $panic();
  return x[0];
}
function $be(x, n) {
  const out = new Uint8Array(n);
  if (n === 8) {
    new DataView(out.buffer).setBigUint64(0, x);
  } else {
    // The emitter only admits u32 and u64 here. Each store truncates
    // to one byte and the returned array remains independently owned.
    out[0] = x >>> 24;
    out[1] = x >>> 16;
    out[2] = x >>> 8;
    out[3] = x;
  }
  return out;
}
function $overwrite(dest, src) {
  if (dest.length !== src.length) $panic();
  for (let i = 0; i < src.length; ++i) dest[i] = src[i];
}
