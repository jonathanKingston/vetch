// Trusted mode-25 bytecode only. false is an esbuild constant.
// Binaryen minimizes the exports memory, run, CODE and REGISTERS to a, b, c and d.
// One shape table drives both JS unpacking and JS execution.
// Bits 0..2 select d, x, y. Bit 3 selects a branch field.
const shapes = [0, 0, 8, 8, 3, 3, 7, 7, 7, 7, 7, 3, 14, 14, 14, 14, 1, 14, 14, 3, 11, 2, 7, 7, 7, 10, 10];
const shape = (op) => (op < 32 ? shapes[op] : +(op < 48));
const word = (a, i) => a[i] | (a[i + 1] << 8);
const max = 4294967295;
function bad() {
  throw Error("bad stream program");
}

export function unpack(a, start) {
  const n = a.length - 16;
  if (start > n || word(a, n + 14) !== n) bad();
  const pos = [start],
    prev = [0, 0, 0];
  for (let i = n; i < n + 16; i += 2) pos.push(word(a, i));
  const ends = pos.slice(1);
  const next = (k) => a[pos[k]++];
  // Copy even a Buffer view. Never write into the source bytes.
  const b = new Uint8Array(a.subarray(0, n));
  let i = start;
  while (pos[0] < ends[0]) {
    const tag = (b[i++] = next(0)),
      op = tag & 63,
      flags = shape(op);
    for (let k = 1; k <= 3; k++)
      if (flags & (1 << (k - 1))) {
        const v = next(k);
        b[i++] = k === 3 ? ~v : (prev[k] += (v >>> 1) ^ -(v & 1));
      }
    if (op === 21) {
      b[i++] = next(6);
      const len = (b[i++] = next(6));
      for (let j = 2 * len + 2; j--;) b[i++] = next(7);
    } else if (flags & 8 || tag & 64) {
      if (tag & 128) b[i++] = next(4) + 64;
      else {
        b[i++] = next(5);
        b[i++] = next(5);
      }
    }
  }
  if (i !== n || ends.some((end, k) => end !== pos[k])) bad();
  return b;
}

function execute(b, i, r, data) {
  const stack = [];
  for (;;) {
    const tag = b[i++],
      op = tag & 63,
      flags = shape(op);
    const d = flags & 1 ? b[i++] : op - 15;
    const slot = flags & 2 ? b[i++] : 0;
    const x = r[slot],
      y = flags & 4 ? r[b[i++]] : 0;
    let jump = tag & 64;
    if (op === 0) {
      if (!stack.length) return true;
      i = stack.pop();
    } else if (op === 1) return false;
    else if (op < 4) {
      if (op === 3) stack.push(i + 2 - (tag >>> 7));
      jump = true;
    } else if (op === 21) {
      const k = x - b[i++],
        n = b[i++] + 1;
      i = (k >= 0 && k < n && word(b, i + 2 * k)) || i + 2 * n;
    } else if (op === 20) {
      jump = x >= data.length;
      if (!jump) r[d] = data[r[slot]++];
    } else if (op === 16 || op >= 48) {
      if (++r[d] > max) return false;
    } else if (op >= 32) r[d] = op - 32;
    else if (op === 4) r[d] = x;
    else if (op === 5 || op === 19) {
      if (x >= (op === 5 ? data.length : word(b, 2))) return false;
      r[d] = op === 5 ? data[x] : b[x + 4];
    } else if (op === 6 || op === 24) {
      if ((r[d] = op === 6 ? x + y : x * y) > max) return false;
    } else if (op === 22) {
      if (x < y) return false;
      r[d] = x - y;
    } else if (op === 23) {
      if (!y) return false;
      r[d] = x % y || 0;
    } else if (op === 11) r[d] = +!x;
    else {
      // Zero tests omit y. Scalar comparisons and conditional jumps
      // differ by five. The only remaining two tests are >= and <=.
      const cmp = op < 12 ? op : op >= 25 ? op - 18 : op - 5;
      const yes =
        cmp === 7
          ? x === y
          : cmp === 8
            ? x !== y
            : cmp === 9
              ? x < y
              : cmp === 10
                ? x > y
                : cmp === 12
                  ? x >= y
                  : x <= y;
      if (flags & 8) jump = yes;
      else r[d] = +yes;
    }
    if (jump) i = tag & 128 ? i + b[i] - 64 : word(b, i);
    else if (flags & 8) i += 2 - (tag >>> 7);
  }
}

export function createRuntime(module) {
  return {
    load(a) {
      if (word(a, 0) !== 4 + 256 * 25) bad();
      const api = Object.create(null);
      let pos = 4 + word(a, 2),
        b,
        vm,
        r,
        base;
      function byte() {
        if (pos >= a.length) bad();
        return a[pos++];
      }
      const two = () => byte() + 256 * byte();
      const list = (fn) => Array.from({ length: byte() }, fn);
      function num() {
        const n = byte();
        return n < 128 ? n : n - 128 + 128 * num();
      }
      function registers() {
        r = false ? new Float64Array(vm.a.buffer, vm.d, 256) : new Float64Array(256);
      }
      if (false) {
        vm = new WebAssembly.Instance(module).exports;
        base = vm.a.buffer.byteLength;
      }
      registers();
      const high = 256 - byte();
      for (let j = 256; j > high;) r[--j] = num();
      const size = two(),
        names = new TextDecoder().decode(a.subarray(pos, (pos += size))).split("\0");
      let at = 0;
      for (let j = byte(); j--;) {
        const name = names[at++],
          entry = two(),
          args = list(() => [byte(), byte()]);
        const first = byte(),
          fields = list(() => [names[at++], byte()]),
          flag = !fields.length && byte();
        function call(chunk) {
          if (!b) throw Error("released program");
          if (!(chunk instanceof Uint8Array) || chunk.length > max)
            throw TypeError("Expected a Rust byte slice");
          const n = chunk.length;
          if (false) {
            const extra = base + n - vm.a.buffer.byteLength;
            if (extra > 0) {
              vm.a.grow(Math.ceil(extra / 65536));
              registers();
            }
            new Uint8Array(vm.a.buffer, base).set(chunk);
          }
          r.fill(0, 32, high);
          r[32] = n;
          let k = 1;
          for (const [slot, bool] of args) {
            const x = arguments[k++];
            if (bool) {
              if (typeof x !== "boolean") throw TypeError("Expected a Rust bool");
            } else if (!Number.isInteger(x) || x < 0 || x > max) throw RangeError("Expected a Rust u32");
            r[slot] = x;
          }
          if (!(false ? vm.b(entry, base, n) : execute(b, entry, r, chunk))) throw Error("Rust panic");
          if (!fields.length) return flag ? !!r[first] : r[first];
          const obj = {};
          let p = first;
          for (const [key, bool] of fields) {
            const v = r[p++];
            obj[key] = bool ? !!v : v;
          }
          return obj;
        }
        api[name] = Object.defineProperty(call, "length", { value: args.length + 1 });
      }
      if (at + 1 !== names.length) bad();
      b = unpack(a, pos);
      if (false) new Uint8Array(vm.a.buffer, vm.c).set(b);
      a = null;
      return {
        exports: api,
        dispose() {
          b = r = vm = null;
        },
      };
    },
  };
}
