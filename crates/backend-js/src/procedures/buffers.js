function $buffer(a, length, byte, mutable) {
  const view = byte ? a instanceof Uint8Array : a instanceof Uint32Array;
  if ((!view && !Array.isArray(a)) || a.length !== length) $invalid();
  if (!view) {
    for (let i = 0; i < length; i++) {
      const d = Object.getOwnPropertyDescriptor(a, i);
      if (!d || (mutable && !d.writable)) $invalid();
      $number(byte ? "U8" : "U32", d.value);
    }
  }
  return {
    get value() { return a; },
    set value(v) {
      if (!mutable || v.length !== length) $panic();
      for (let i = 0; i < length; i++) a[i] = v[i];
    }
  };
}
function $disjoint(a, b) {
  if (a === b || (ArrayBuffer.isView(a) && ArrayBuffer.isView(b) && a.buffer === b.buffer &&
      a.byteOffset < b.byteOffset + b.byteLength && b.byteOffset < a.byteOffset + a.byteLength)) $invalid();
}
function $blocks(a, length, mutable) {
  if (!Array.isArray(a)) $invalid();
  const rows = [];
  for (let i = 0; i < a.length; i++) {
    const d = Object.getOwnPropertyDescriptor(a, i);
    if (!d) $invalid();
    const row = $buffer(d.value, length, true, false).value;
    for (const other of mutable) $disjoint(other, row);
    rows.push(row);
  }
  return {value: rows};
}
function $chunks(ref, n) {
  if (n === 0n) $panic();
  n = Number(n);
  let i = 0;
  const a = ref.value;
  return { next() {
    if (a.length - i < n) return $tag(0);
    const value = a.slice(i, i + n);
    i += n;
    return $tag(1, {value});
  }};
}
function $zip(left, right) {
  return { next() {
    const x = $next(left);
    if (!x.tag) return $tag(0);
    const y = $next(right);
    return y.tag ? $tag(1, $tag(0, x.fields[0], y.fields[0])) : $tag(0);
  }};
}
function $intoArray(ref, n) {
  return ref.value.length === n ? $tag(0, Array.from(ref.value)) : $tag(1, $tag(0));
}
function $bigEndian(a) {
  return (a[0] << 24 | a[1] << 16 | a[2] << 8 | a[3]) >>> 0;
}
function $rotate(x, n) { return (x >>> n | x << (32 - n)) >>> 0; }
