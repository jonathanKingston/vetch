// The only public values in this profile are scalars or checked buffers.
// References, tagged values and iterators stay within the generated module.
function $panic() { throw new Error("Rust panic"); }
function $invalid() { throw new TypeError("Invalid Rust value"); }
function $number(kind, value) {
  if (kind === "Bool") {
    if (typeof value !== "boolean") $invalid();
  } else if (kind === "F64") {
    if (typeof value !== "number") $invalid();
  } else if (kind === "U64") {
    if (typeof value !== "bigint" || value < 0n || value > 18446744073709551615n) $invalid();
  } else {
    const lo = kind === "I32" ? -2147483648 : 0;
    const hi = kind === "I32" ? 2147483647 : kind === "U8" ? 255 : 4294967295;
    if (!Number.isInteger(value) || value < lo || value > hi || Object.is(value, -0)) $invalid();
  }
}
class $Ref {
  constructor(storage, index) { this.storage = storage; this.index = index; }
  get value() { return this.storage[this.index]; }
  set value(v) { this.storage[this.index] = v; }
}
function $copy(a) {
  if (Array.isArray(a) || ArrayBuffer.isView(a)) {
    const result = [];
    for (let i = 0; i < a.length; i++) result.push($copy(a[i]));
    return result;
  }
  // Copy product fields by value. A shared reference inside a product
  // continues to point to the original slot.
  if (typeof a === "object" && Object.hasOwn(a, "fields")) {
    return {tag: a.tag, fields: $copy(a.fields)};
  }
  return a;
}
function $index(borrow, i) {
  if (i < 0n || i >= borrow.value.length) $panic();
  return new $Ref(borrow.value, Number(i));
}
function $tag(tag, ...fields) { return {tag, fields}; }
function $unwrap(sum, expected) {
  if (sum.tag !== expected) $panic();
  return sum.fields[0];
}
function $default(sum, expected, other) {
  return sum.tag === expected ? sum.fields[0] : other;
}
function $apply(op, fn, option, fallback, env) {
  if (option.tag === 0) {
    if (op === "Map") return $tag(0);
    if (op === "MapOr") return fallback;
    return op === "NoneOr";
  }
  const result = fn(env, $tag(0, option.fields[0]));
  return op === "Map" ? $tag(1, result) : result;
}
function $branch(result) {
  return result.tag === 0 ? $tag(0, result.fields[0]) : $tag(1, result);
}
function $items(ref) {
  let i = 0;
  const a = ref.value;
  return { next() {
    return i < a.length ? $tag(1, new $Ref(a, i++)) : $tag(0);
  }};
}
function $enumerate(iter) {
  let i = 0n;
  return { next() {
    const v = $next(iter);
    return v.tag ? $tag(1, $tag(0, i++, v.fields[0])) : $tag(0);
  }};
}
function $reverse(range) {
  range.reverse = true;
  return range;
}
function $next(iter) {
  if (Object.hasOwn(iter, "next")) return iter.next();
  const ends = iter.fields;
  const inclusive = Object.hasOwn(iter, "inclusive");
  if (ends[0] > ends[1] || (!inclusive && ends[0] === ends[1])) return $tag(0);
  if (!Object.hasOwn(iter, "reverse")) return $tag(1, ends[0]++);
  return $tag(1, inclusive ? ends[1]-- : --ends[1]);
}
function $bits(kind) {
  return kind === "U8" ? 8 : kind === "U64" || kind === "Usize" ? 64 : 32;
}
function $cast(source, target, x) {
  if (target === "F64") return Number(x);
  const bits = $bits(target);
  const signed = target === "I32";
  if (source === "F64") {
    if (Number.isNaN(x)) x = 0;
    if (bits === 64) {
      if (x >= 2 ** 64) return 18446744073709551615n;
      return x <= 0 ? 0n : BigInt(Math.trunc(x));
    }
    const lo = signed ? -2147483648 : 0;
    const hi = signed ? 2147483647 : bits === 8 ? 255 : 4294967295;
    return Math.max(lo, Math.min(hi, Math.trunc(x))) || 0;
  }
  const n = signed ? BigInt.asIntN(bits, BigInt(x)) : BigInt.asUintN(bits, BigInt(x));
  return bits === 64 ? n : Number(n);
}
function $neg(x) {
  if (x === -2147483648) $panic();
  return -x | 0;
}
function $int(kind, op, mode, a, b) {
  const signed = kind === "I32";
  const bits = $bits(kind);
  if (mode === "Wrap" && bits === 32) {
    const result = op === "Add" ? a + b : op === "Sub" ? a - b : Math.imul(a, b);
    return signed ? result | 0 : result >>> 0;
  }
  const left = BigInt(a), right = BigInt(b);
  if ((op === "Div" || op === "Rem") &&
      (right === 0n || (signed && left === -2147483648n && right === -1n))) {
    return mode === "Option" ? $tag(0) : $panic();
  }
  let n;
  switch (op) {
    case "Add": n = left + right; break;
    case "Sub": n = left - right; break;
    case "Mul": n = left * right; break;
    case "Div": n = left / right; break;
    case "Rem": n = left % right; break;
    default: return $panic();
  }
  const truncated = signed ? BigInt.asIntN(bits, n) : BigInt.asUintN(bits, n);
  if (n !== truncated && mode !== "Wrap") return mode === "Option" ? $tag(0) : $panic();
  const value = bits === 64 ? truncated : Number(truncated);
  return mode === "Option" ? $tag(1, value) : value;
}
function $shift(kind, right, x, n) {
  const bits = $bits(kind);
  if (n < 0 || n >= bits) $panic();
  if (bits === 64) return right ? x >> BigInt(n) : BigInt.asUintN(64, x << BigInt(n));
  if (kind === "I32") return right ? x >> Number(n) : x << Number(n);
  const result = right ? x >>> Number(n) : x << Number(n);
  return bits === 8 ? result & 255 : result >>> 0;
}
