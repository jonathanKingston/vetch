//! JavaScript lowering for a small LLBC subset. Unknown shapes fail at emission.

use crate::llbc::{self, *};
use crate::option_bindings::{NONE_TAG, NONE_VALUE, PAYLOAD, SOME_PREFIX, SOME_SUFFIX, SOME_TAG};
use crate::scalar_bindings::{
    ADD_ONLY_IMPORT, CHECKED_ADD_IMPORT, CHECKED_U32_ADD, SCALAR_IMPORT, STRICT_EQ, STRICT_NE,
};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[path = "byte_loop.rs"]
mod byte_loop;

#[path = "callbacks.rs"]
mod callbacks;

#[path = "numeric_enum.rs"]
mod numeric_enum;

#[path = "fixed_arrays.rs"]
mod fixed_arrays;
#[path = "format_macro.rs"]
mod format_macro;

#[path = "owned.rs"]
mod owned;

#[path = "payload_enum.rs"]
mod payload_enum;

#[path = "result.rs"]
mod result;

#[path = "text_map.rs"]
mod text_map;

#[path = "try_from.rs"]
mod try_from;

type Result<T> = std::result::Result<T, String>;

const BANNER: &str = "// Generated from Charon LLBC.\n";

fn js_string(value: &str) -> String {
    serde_json::to_string(value).expect("serializing a string is infallible")
}

fn decode<T: DeserializeOwned>(value: &Value) -> Result<T> {
    serde_json::from_value(value.clone()).map_err(|err| format!("unsupported LLBC shape: {err}"))
}

fn identifier(name: &str) -> Result<&str> {
    let mut chars = name.chars();
    if chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
    {
        Ok(name)
    } else {
        Err(format!("unsupported identifier: {name:?}"))
    }
}

fn lookup<'a, T>(table: &'a BTreeMap<Id, T>, id: Id, label: &str) -> Result<&'a T> {
    table
        .get(&id)
        .ok_or_else(|| format!("unknown {label} {id}"))
}

fn short_name(meta: &ItemMeta) -> Result<&str> {
    identifier(
        meta.name
            .last()
            .and_then(PathPart::ident)
            .ok_or_else(|| "missing declaration name".to_owned())?,
    )
}

impl Type {
    fn boolean(&self) -> bool {
        matches!(self, Self::Scalar(Scalar::Bool))
    }

    /// `char`, held as its Unicode scalar value (a JavaScript number).
    fn char_(&self) -> bool {
        matches!(self, Self::Scalar(Scalar::Char))
    }

    /// `i32`, a two's-complement integer held as a JavaScript number.
    fn i32(&self) -> bool {
        matches!(self, Self::Scalar(Scalar::Integer(IntegerType::Signed(name))) if name == "I32")
    }

    /// `f64`, which is exactly a JavaScript number.
    fn f64(&self) -> bool {
        matches!(self, Self::Scalar(Scalar::Float(name)) if name == "F64")
    }

    /// The JavaScript guard for a scalar that crosses the public boundary.
    fn scalar_guard(&self) -> Option<(&'static str, Helper)> {
        if self.unsigned("U32") {
            Some(("$u32", Helper::U32))
        } else if self.i32() {
            Some(("$i32", Helper::I32))
        } else if self.f64() {
            Some(("$f64", Helper::F64))
        } else if self.boolean() {
            Some(("$bool", Helper::Bool))
        } else {
            None
        }
    }

    fn byte_slice(&self) -> bool {
        matches!(self, Self::Slice(element, None) if element.get().unsigned("U8"))
    }

    fn borrowed_str(&self) -> bool {
        matches!(self, Self::Ref(_, target, Mutability::Shared) if target.get().builtin("Str"))
    }

    fn borrowed_bytes(&self) -> bool {
        matches!(self, Self::Ref(_, target, Mutability::Shared) if target.get().byte_slice())
    }

    fn builtin(&self, name: &str) -> bool {
        matches!(self, Self::Adt(adt) if adt.builtin.as_deref() == Some(name))
    }

    fn unit(&self) -> bool {
        matches!(self, Self::Adt(adt) if adt.builtin.as_deref() == Some("Tuple")
            && adt.generics.values().all(Vec::is_empty))
    }

    fn host_type(&self) -> bool {
        self.unsigned("U32")
            || self.i32()
            || self.f64()
            || self.boolean()
            || self.unit()
            || matches!(self, Self::Ref(_, target, Mutability::Shared) if target.get().builtin("Str"))
    }

    fn public_type(&self) -> Option<&'static str> {
        if self.unsigned("U32") || self.unsigned("U8") || self.i32() || self.f64() {
            Some("number")
        } else if self.unsigned("U64") {
            Some("bigint")
        } else if self.boolean() {
            Some("boolean")
        } else if self.unit() {
            Some("void")
        } else {
            None
        }
    }
}

fn constant(value: &Constant) -> Result<String> {
    match &value.kind {
        ConstantKind::Integer(IntegerConstant::Unsigned(width, value))
            if width == "U32" || width == "Usize" || width == "U8" =>
        {
            let number = value
                .parse::<u32>()
                .map_err(|_| format!("integer outside supported range: {value}"))?;
            if width == "U8" && number > u8::MAX.into() {
                return Err(format!("integer outside u8 range: {value}"));
            }
            Ok(number.to_string())
        }
        ConstantKind::Integer(IntegerConstant::Unsigned(width, value)) if width == "U64" => {
            let number = value
                .parse::<u64>()
                .map_err(|_| format!("integer outside u64 range: {value}"))?;
            Ok(format!("{number}n"))
        }
        ConstantKind::Integer(IntegerConstant::Signed(width, value)) if width == "I32" => {
            let number = value
                .parse::<i32>()
                .map_err(|_| format!("integer outside i32 range: {value}"))?;
            Ok(if number < 0 {
                format!("({number})")
            } else {
                number.to_string()
            })
        }
        ConstantKind::Float(float) if float.ty == "F64" => {
            let bits = float
                .bits
                .parse::<u64>()
                .map_err(|_| format!("invalid f64 bits: {}", float.bits))?;
            Ok(f64_literal(f64::from_bits(bits)))
        }
        ConstantKind::Bool(value) => Ok(value.to_string()),
        ConstantKind::Char(value) => {
            let mut chars = value.chars();
            match (chars.next(), chars.next()) {
                (Some(c), None) => Ok(u32::from(c).to_string()),
                _ => Err("invalid char literal".into()),
            }
        }
        ConstantKind::Str(value) => Ok(js_string(value)),
        _ => Err("unsupported constant".into()),
    }
}

/// An exact JavaScript expression for an `f64`. Rust's `Debug` output is the
/// shortest decimal that round-trips, which JavaScript parses to the same
/// double. `NaN` and `Infinity` are globals a module could shadow, so they
/// are spelled as arithmetic.
fn f64_literal(value: f64) -> String {
    if value.is_nan() {
        "(0 / 0)".into()
    } else if value.is_infinite() {
        if value > 0.0 { "(1 / 0)" } else { "(-1 / 0)" }.into()
    } else if value.is_sign_negative() {
        format!("({value:?})")
    } else {
        format!("{value:?}")
    }
}

/// The name of a scalar type the default emitter holds as a JS value.
fn scalar_name(ty: &Type) -> Option<&'static str> {
    [("U8", "u8"), ("U32", "u32"), ("Usize", "usize")]
        .into_iter()
        .find(|(width, _)| ty.unsigned(width))
        .map(|(_, name)| name)
        .or_else(|| {
            if ty.i32() {
                Some("i32")
            } else if ty.f64() {
                Some("f64")
            } else if ty.boolean() {
                Some("bool")
            } else if ty.char_() {
                Some("char")
            } else {
                None
            }
        })
}

/// A numeric `as` cast that leaves the JavaScript value unchanged.
fn identity_cast(target: &Type, source: &Type) -> bool {
    (target.unsigned("Usize") && (source.unsigned("U8") || source.word()))
        || (target.unsigned("U32") && source.unsigned("Usize"))
        // A `char` is its scalar value; `u8 as char` is always a valid one.
        || (target.unsigned("U32") && source.char_())
        || (target.char_() && source.unsigned("U8"))
        || (target.unsigned("U32") && (source.unsigned("U8") || source.unsigned("U32")))
        || (target.i32() && (source.unsigned("U8") || source.i32()))
        || (target.f64()
            && (source.unsigned("U8") || source.unsigned("U32") || source.i32() || source.f64()))
}

/// Pinned Charon keeps the standard primitive constant initializer opaque.
fn primitive_u32_max(global: &GlobalDeclaration, decl: &Declaration) -> bool {
    use serde_json::json;
    let ty = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let empty = json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]});
    let binder = json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]});
    let name = json!([{"Ident":["core",0]},{"Ident":["num",0]},
        {"Impl":{"Ty":{"params":binder,"skip_binder":ty,"kind":"InherentImplBlock"}}},
        {"Ident":["MAX",0]}]);
    let attrs = |row: &Value| {
        row["is_local"] == false
            && row["is_extern"] == false
            && row["opacity"] == "Foreign"
            && row.get("lang_item") == Some(&Value::Null)
            && row.get("diagnostic_item") == Some(&Value::Null)
    };
    let typed_path = |path: &[PathPart]| {
        matches!(path, [
            PathPart::Ident{ident:(core,c)}, PathPart::Ident{ident:(num,n)},
            PathPart::Other(impl_ty), PathPart::Ident{ident:(max,m)}
        ] if core=="core" && num=="num" && max=="MAX" && *c==0 && *n==0 && *m==0 && *impl_ty==name[2])
    };
    global.global_kind == "NamedConst"
        && global.ty == ty
        && global.src == "Normal"
        && global.generics == binder
        && global.item_meta["name"] == name
        && attrs(&global.item_meta)
        && global.item_meta["has_errors"] == false
        && global.value
            == json!({"Untagged":{"kind":{"Call":[{"kind":{"Fun":decl.def_id},
            "generics":empty},[]]},"ty":ty}})
        && !decl.item_meta.is_local
        && !decl.item_meta.is_extern
        && decl.item_meta.opacity == "Foreign"
        && decl.item_meta.lang_item.is_none()
        && decl.item_meta.diagnostic_item.is_null()
        && typed_path(&decl.item_meta.name)
        && serde_json::to_value(&decl.generics).ok().as_ref() == Some(&binder)
        && decl.src == json!({"GlobalInitializer":{"id":global.def_id,"generics":empty}})
        && decl.signature
            == json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[],"output":ty})
        && decl.body == "Opaque"
}

/// The literal a `const` initializer returns, when its body is just
/// `_0 = const value; return`. Reads inline it and the initializer is not emitted.
fn const_literal(decl: &Declaration) -> Result<Option<String>> {
    if decl.src.get("GlobalInitializer").is_none() {
        return Ok(None);
    }
    let Body::Structured(body) = decode(&decl.body)? else {
        return Ok(None);
    };
    let statements: Vec<_> = body
        .body
        .statements
        .iter()
        .filter(|s| {
            !matches!(
                s.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
            )
        })
        .collect();
    if let [assign, last] = statements.as_slice()
        && let StatementKind::Assign(target, Rvalue::Use(Operand::Const(value), _)) = &assign.kind
        && matches!(target.kind, PlaceKind::Local(0))
        && matches!(last.kind, StatementKind::Return)
    {
        return constant(value.get()).map(Some);
    }
    Ok(None)
}

/// A numeric `as` cast that needs code: wrapping between `u32` and `i32`,
/// truncation to `u8`, and Rust's saturating float-to-integer conversion
/// (`NaN` becomes 0).
fn converting_cast(target: &Type, source: &Type, value: &str) -> Option<(String, Option<Helper>)> {
    if target.unsigned("U8") && (source.word() || source.char_()) {
        // A non-negative value: `% 256` keeps its low byte.
        Some((format!("({value} % 256)"), None))
    } else if target.unsigned("U8") && source.i32() {
        // `&` reads the 32-bit pattern, so this keeps the low byte of a negative value too.
        Some((format!("({value} & 255)"), None))
    } else if target.word() && source.i32() {
        Some((format!("({value} >>> 0)"), None))
    } else if target.i32() && source.word() {
        Some((format!("({value} | 0)"), None))
    } else if target.i32() && source.f64() {
        Some((format!("$f64_to_i32({value})"), Some(Helper::FloatCast)))
    } else if target.unsigned("U32") && source.f64() {
        Some((format!("$f64_to_u32({value})"), Some(Helper::FloatCast)))
    } else {
        None
    }
}

/// `wrapping_*` and `checked_*` methods of `u32` and `i32` from `core::num`.
/// Wrapping results reduce modulo 2^32 (`>>> 0` for `u32`, `| 0` or
/// `Math.imul` for `i32`); wrapping shifts mask the amount to five bits, as
/// both Rust and JavaScript do. Checked methods return `null` or
/// `{ value }`, the Option layout from `proof/LlbcOption.lean`.
fn scalar_method(
    meta: &ItemMeta,
    name: &str,
    operands: &[Operand],
    args: &[String],
    destination: &Type,
) -> Result<Option<(String, Option<Helper>)>> {
    let [root, num, PathPart::Other(_), _] = meta.name.as_slice() else {
        return Ok(None);
    };
    if root.ident() != Some("core") || num.ident() != Some("num") {
        return Ok(None);
    }
    let Some(receiver) = operands.first().map(Operand::ty) else {
        return Ok(None);
    };
    let unsigned = receiver.unsigned("U32");
    if !unsigned && !receiver.i32() {
        return Ok(None);
    }
    let same = |operand: &Operand| {
        if unsigned {
            operand.ty().unsigned("U32")
        } else {
            operand.ty().i32()
        }
    };
    let amount = |operand: &Operand| operand.ty().unsigned("U32");
    let wrap = |code: String| {
        if unsigned {
            format!("({code} >>> 0)")
        } else {
            format!("({code} | 0)")
        }
    };
    let returns_self = if unsigned {
        destination.unsigned("U32")
    } else {
        destination.i32()
    };
    let code = match (name, operands, args) {
        ("rotate_right", [_, b], [x, y]) if unsigned && amount(b) && returns_self => {
            (wrap(format!("(({x} >>> {y}) | ({x} << (32 - {y})))")), None)
        }
        ("wrapping_add", [_, b], [x, y]) if same(b) && returns_self => {
            (wrap(format!("{x} + {y}")), None)
        }
        ("wrapping_sub", [_, b], [x, y]) if same(b) && returns_self => {
            (wrap(format!("{x} - {y}")), None)
        }
        ("wrapping_mul", [_, b], [x, y]) if same(b) && returns_self => {
            (wrap(format!("Math.imul({x}, {y})")), None)
        }
        ("wrapping_neg", [_], [x]) if returns_self => (wrap(format!("0 - {x}")), None),
        ("wrapping_shl", [_, b], [x, y]) if amount(b) && returns_self => {
            (wrap(format!("{x} << {y}")), None)
        }
        ("wrapping_shr", [_, b], [x, y]) if amount(b) && returns_self => {
            let operator = if unsigned { ">>>" } else { ">>" };
            (format!("({x} {operator} {y})"), None)
        }
        (
            "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "checked_rem",
            [_, b],
            [x, y],
        ) if same(b) => {
            let kind = if unsigned { "u32" } else { "i32" };
            let op = &name["checked_".len()..];
            (
                format!("$checked_{kind}_{op}({x}, {y})"),
                Some(Helper::Checked),
            )
        }
        ("checked_neg", [_], [x]) if !unsigned => {
            (format!("$checked_i32_sub(0, {x})"), Some(Helper::Checked))
        }
        _ => return Err(format!("unsupported integer method {name:?}")),
    };
    Ok(Some(code))
}

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Helper {
    Scalar,
    ScalarAdd,
    ScalarAddShared,
    Bool,
    Bytes,
    Index,
    U32,
    I32,
    F64,
    I32Ops,
    U32Ops,
    Shift,
    U8,
    U8Add,
    U8Mul,
    U64,
    U64Add,
    U64Sub,
    Range,
    RangeInclusive,
    RangeBack,
    RangeInclusiveBack,
    StepBy,
    SliceIter,
    Chars,
    Enumerate,
    Unwrap,
    UnwrapOr,
    UnwrapOk,
    UnwrapOkOr,
    ParseDecimal,
    ParsedOr,
    U32List,
    I32List,
    Checked,
    FloatCast,
    // Modules without an opaque map keep the original combined text block.
    TextBundle,
    Text,
    TextList,
    Utf8,
    Remove,
    TextMap,
    Push,
    Patterns,
    Fixed,
    Slot,
    Overwrite,
    Chunks,
}

impl Helper {
    fn source(self) -> &'static str {
        match self {
            Self::Fixed => fixed_arrays::BOUNDARY,
            Self::Chunks => fixed_arrays::CHUNKS,
            Self::Slot => fixed_arrays::SLOT,
            Self::Overwrite => fixed_arrays::WRITE,
            Self::Scalar => SCALAR_IMPORT,
            Self::ScalarAdd => ADD_ONLY_IMPORT,
            Self::ScalarAddShared => CHECKED_ADD_IMPORT,
            Self::Bool => {
                r#"function $bool(value) {
  if (typeof value !== "boolean") throw new TypeError("Expected a Rust bool");
}"#
            }
            Self::Bytes => {
                r#"function $bytes(value) {
  if (!(value instanceof Uint8Array) || value.length > 0xffffffff) {
    throw new TypeError("Expected a Rust byte slice");
  }
}"#
            }
            Self::Index => {
                r#"function $index(array, index) {
  if (index >= array.length) throw new Error("Rust panic");
  return array[index];
}"#
            }
            Self::U32 => {
                r#"function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}"#
            }
            // Returns its argument, in the shape `proof/JsCoreSym.lean`'s `u8Guard?` reads.
            Self::U8 => {
                r#"function $u8(value) {
  if (Number.isInteger(value)) {
    if (value < 0) throw new RangeError("Expected a Rust u8");
    if (value > 255) throw new RangeError("Expected a Rust u8");
  } else {
    throw new RangeError("Expected a Rust u8");
  }
  return value;
}"#
            }
            // `+=` and a range test, the forms `proof/JsCoreSym.lean` reads.
            Self::U8Add => {
                r#"function $u8_add(left, right) {
  let value = left;
  value += right;
  if (value > 255) throw new Error("Rust panic");
  return value;
}"#
            }
            // The checked `u32` product (never out of range on bytes) and a range test.
            Self::U8Mul => {
                r#"function $u8_mul(left, right) {
  const product = $u32_mul(left, right);
  if (product > 255) throw new Error("Rust panic");
  return product;
}"#
            }
            // A `u64` is a BigInt, as wasm-bindgen passes it. The guard has the
            // shape `proof/JsCoreSym.lean`'s `guardTy?` reads as `Ty.u64`.
            Self::U64 => {
                r#"function $u64(value) {
  if (typeof value !== "bigint" || value < 0n || value > 18446744073709551615n) throw new RangeError("Expected a Rust u64");
}"#
            }
            // Checked `u64` `+` and `-`, in the shape `helper64?` reads.
            Self::U64Add => {
                r#"function $u64_add(left, right) {
  const sum = left + right;
  if (sum > 18446744073709551615n) throw new Error("Rust panic");
  return sum;
}"#
            }
            Self::U64Sub => {
                r#"function $u64_sub(left, right) {
  const difference = left - right;
  if (difference < 0n) throw new Error("Rust panic");
  return difference;
}"#
            }
            Self::I32 => {
                r#"function $i32(value) {
  if (!Number.isInteger(value) || value < -0x80000000 || value > 0x7fffffff || Object.is(value, -0)) {
    throw new RangeError("Expected a Rust i32");
  }
}"#
            }
            Self::F64 => {
                r#"function $f64(value) {
  if (typeof value !== "number") throw new TypeError("Expected a Rust f64");
}"#
            }
            Self::I32Ops => {
                r#"function $i32_checked(value) {
  if (value < -0x80000000 || value > 0x7fffffff) throw new Error("Rust panic");
  return value | 0;
}
function $i32_div(left, right) {
  if (right === 0 || (left === -0x80000000 && right === -1)) throw new Error("Rust panic");
  return (left / right) | 0;
}
function $i32_rem(left, right) {
  if (right === 0 || (left === -0x80000000 && right === -1)) throw new Error("Rust panic");
  return (left % right) | 0;
}"#
            }
            Self::U32Ops => {
                r#"function $u32_mul(left, right) {
  const product = left * right;
  if (product > 0xffffffff) throw new Error("Rust panic");
  return product;
}
function $u32_div(left, right) {
  if (right === 0) throw new Error("Rust panic");
  return Math.floor(left / right);
}
function $u32_rem(left, right) {
  if (right === 0) throw new Error("Rust panic");
  return left % right;
}"#
            }
            Self::Checked => {
                r#"function $some(value, low, high) {
  // `+ 0` turns an i32 product such as `0 * -1` from -0 into 0.
  return value < low || value > high ? null : { value: value + 0 };
}
function $checked_u32_add(left, right) { return $some(left + right, 0, 0xffffffff); }
function $checked_u32_sub(left, right) { return $some(left - right, 0, 0xffffffff); }
function $checked_u32_mul(left, right) { return $some(left * right, 0, 0xffffffff); }
function $checked_u32_div(left, right) {
  return right === 0 ? null : { value: Math.floor(left / right) };
}
function $checked_u32_rem(left, right) { return right === 0 ? null : { value: left % right }; }
function $checked_i32_add(left, right) { return $some(left + right, -0x80000000, 0x7fffffff); }
function $checked_i32_sub(left, right) { return $some(left - right, -0x80000000, 0x7fffffff); }
function $checked_i32_mul(left, right) { return $some(left * right, -0x80000000, 0x7fffffff); }
function $checked_i32_div(left, right) {
  return right === 0 || (left === -0x80000000 && right === -1) ? null : { value: (left / right) | 0 };
}
function $checked_i32_rem(left, right) {
  return right === 0 || (left === -0x80000000 && right === -1) ? null : { value: (left % right) | 0 };
}"#
            }
            // `Option` is `null | { value }` (proof/LlbcOption.lean) and
            // `Result` is `{ ok } | { err }` (proof/LlbcResult.lean); see
            // proof/ScalarUnwrap.lean.
            Self::Unwrap => {
                r#"function $unwrap(option) {
  if (option === null) throw new Error("Rust panic");
  return option.value;
}"#
            }
            Self::UnwrapOr => {
                r#"function $unwrap_or(option, fallback) {
  return option === null ? fallback : option.value;
}"#
            }
            Self::UnwrapOk => {
                r#"function $unwrap_ok(result) {
  if (!Object.hasOwn(result, "ok")) throw new Error("Rust panic");
  return result.ok;
}"#
            }
            Self::UnwrapOkOr => {
                r#"function $unwrap_ok_or(result, fallback) {
  return Object.hasOwn(result, "ok") ? result.ok : fallback;
}"#
            }
            // Each step starts within 32 bits, so even the first overflowing
            // multiply-add is exact in JS. Unlike parseInt, consume all input.
            // A parse error is `undefined`: the opaque ParseIntError is never
            // observed, only discarded by `unwrap_or` (`$parsed_or`). Digits,
            // signs and the UTF-16 units of any other character never collide,
            // so reading code units agrees with Rust reading UTF-8 bytes.
            Self::ParseDecimal => {
                r#"function $parse_decimal(text, signed) {
  const length = text.length;
  if (length === 0) return undefined;
  const first = text.charCodeAt(0);
  const negative = signed && first === 45;
  let i = negative || first === 43 ? 1 : 0;
  if (i === length) return undefined;
  const limit = signed ? (negative ? 2147483648 : 2147483647) : 4294967295;
  let value = 0;
  while (i < length) {
    const digit = text.charCodeAt(i) - 48;
    if (digit < 0 || digit > 9) return undefined;
    value = value * 10 + digit;
    if (value > limit) return undefined;
    i += 1;
  }
  return negative ? 0 - value : value;
}"#
            }
            Self::ParsedOr => {
                r#"function $parsed_or(result, fallback) {
  return result === undefined ? fallback : result;
}"#
            }
            // Guards for a sorted `Vec<u32>` or `Vec<i32>` argument, written
            // without closures so the Lean checker reads them
            // (proof/JsCoreSortExport.lean).
            Self::U32List => {
                r#"function $u32_list(value) {
  if (!Array.isArray(value)) return false;
  let i = 0;
  while (i < value.length) {
    const item = value[i];
    if (!(Number.isInteger(item) && item >= 0 && item <= 0xffffffff)) return false;
    i = i + 1;
  }
  return true;
}"#
            }
            Self::I32List => {
                r#"function $i32_list(value) {
  if (!Array.isArray(value)) return false;
  let i = 0;
  while (i < value.length) {
    const item = value[i];
    if (!(Number.isInteger(item) && item >= -0x80000000 && item <= 0x7fffffff && !Object.is(item, -0))) return false;
    i = i + 1;
  }
  return true;
}"#
            }
            // `Range::next` and `RangeInclusive::next` for u32 and i32
            // (proof/ScalarRanges.lean). `start` only advances while it is
            // below `end`, so `++` never leaves the element type.
            Self::Range => {
                r#"function $range_next(range) {
  if (range.start >= range.end) return null;
  return { value: range.start++ };
}"#
            }
            Self::RangeInclusive => {
                r#"function $range_inclusive_next(range) {
  if (range.exhausted || range.start > range.end) return null;
  if (range.start < range.end) return { value: range.start++ };
  range.exhausted = true;
  return { value: range.start };
}"#
            }
            // `next` on `(a..b).rev()` and `(a..=b).rev()`: `next_back` on the
            // same range object. `end` only falls while it is above `start`.
            Self::RangeBack => {
                r#"function $range_next_back(range) {
  if (range.start >= range.end) return null;
  return { value: --range.end };
}"#
            }
            Self::RangeInclusiveBack => {
                r#"function $range_inclusive_next_back(range) {
  if (range.exhausted || range.start > range.end) return null;
  if (range.start < range.end) return { value: range.end-- };
  range.exhausted = true;
  return { value: range.end };
}"#
            }
            // `(a..b).step_by(n)`: `step_by(0)` panics; `next` yields `start`
            // and advances by `step` only while that stays below `end`, so the
            // sum never leaves the element type.
            // `next` on `slice::Iter<T>` of a scalar `T`: a shared borrow of
            // an element is the element's value.
            Self::SliceIter => {
                r#"function $slice_next(iter) {
  if (iter.index >= iter.array.length) return null;
  return { value: iter.array[iter.index++] };
}"#
            }
            // `next` on `str::chars()`: well-formed text has no lone
            // surrogates, so each code point is one Rust `char`.
            Self::Chars => {
                r#"function $chars_next(iter) {
  if (iter.index >= iter.text.length) return null;
  const value = iter.text.codePointAt(iter.index);
  iter.index += value > 0xffff ? 2 : 1;
  return { value };
}"#
            }
            // `next` on `.enumerate()`: the inner item paired with a `usize`
            // count. Rust steps the inner iterator before checking overflow;
            // an exhausted inner iterator never advances the count.
            Self::Enumerate => {
                r#"function $enumerate_next(iter, next) {
  const item = next(iter.inner);
  if (item === null) return null;
  if (iter.count === 0xffffffff) throw new Error("Rust panic");
  return { value: [iter.count++, item.value] };
}"#
            }
            Self::StepBy => {
                r#"function $step_by(range, step) {
  if (step === 0) throw new Error("Rust panic");
  return { start: range.start, end: range.end, step };
}
function $step_by_next(range) {
  if (range.start >= range.end) return null;
  const value = range.start;
  range.start = range.end - value > range.step ? value + range.step : range.end;
  return { value };
}"#
            }
            Self::Shift => {
                r#"function $shift(amount) {
  if (amount < 0 || amount > 31) throw new Error("Rust panic");
  return amount;
}"#
            }
            Self::FloatCast => {
                r#"function $f64_to_i32(value) {
  if (value !== value) return 0;
  return Math.trunc(Math.min(Math.max(value, -0x80000000), 0x7fffffff)) | 0;
}
function $f64_to_u32(value) {
  if (value !== value) return 0;
  return Math.trunc(Math.min(Math.max(value, 0), 0xffffffff)) >>> 0;
}"#
            }
            Self::TextMap => text_map::SOURCE,
            Self::Push => "function $push(array, item) {\n  array.push(item);\n}",
            // Rust inserts an empty pattern's replacement between characters,
            // not between UTF-16 code units.
            Self::Patterns => {
                r#"function $replace(text, from, to) {
  return from === "" ? to + Array.from(text, char => char + to).join("") : text.split(from).join(to);
}
function $splitOnce(text, pattern) {
  const at = text.indexOf(pattern);
  return at < 0 ? null : { value: [text.slice(0, at), text.slice(at + pattern.length)] };
}"#
            }
            Self::TextBundle => {
                r#"const $utf8 = new TextEncoder();
function $text(value) {
  return typeof value === "string" && value.isWellFormed();
}
function $list(value, accepts) {
  if (!Array.isArray(value)) return false;
  for (let i = 0; i < value.length; i++) if (!accepts(value[i])) return false;
  return true;
}
function $remove(value, index) {
  if (index >= value.length) throw new Error("Rust panic");
  return value.splice(index, 1)[0];
}"#
            }
            Self::Text => {
                r#"function $text(value) {
  return typeof value === "string" && value.isWellFormed();
}"#
            }
            Self::TextList => {
                r#"function $list(value, accepts) {
  if (!Array.isArray(value)) return false;
  for (let i = 0; i < value.length; i++) if (!accepts(value[i])) return false;
  return true;
}"#
            }
            Self::Utf8 => "const $utf8 = new TextEncoder();",
            Self::Remove => {
                r#"function $remove(value, index) {
  if (index >= value.length) throw new Error("Rust panic");
  return value.splice(index, 1)[0];
}"#
            }
        }
    }
}

struct Module {
    functions: BTreeMap<Id, Declaration>,
    records: BTreeMap<Id, TypeDeclaration>,
    globals: BTreeMap<Id, GlobalDeclaration>,
    traits: BTreeMap<Id, TraitDeclaration>,
    trait_impls: Vec<Value>,
    bindings: Bindings,
    /// Functions reified to function pointers, which the host may call back.
    callbacks: BTreeSet<Id>,
}

#[derive(Default)]
struct Emission {
    helpers: BTreeSet<Helper>,
    imports: Vec<(Id, String)>,
    stable_imports: BTreeMap<String, String>,
    owned_guards: BTreeMap<Id, String>,
    /// Set by string features under the Lean checker, which parses `$text`
    /// alone but not the combined text block.
    split_text: bool,
}

impl Emission {
    fn import_host(
        &mut self,
        id: Id,
        stable: bool,
        symbol: &str,
        module: &str,
        imported: &str,
    ) -> Result<String> {
        let imported = identifier(imported)?;
        let line = |alias: &str| {
            format!(
                "import {{ {imported} as {alias} }} from {};",
                js_string(module)
            )
        };
        if stable {
            let alias = format!("$host_{}", identifier(symbol)?);
            self.stable_imports
                .entry(alias.clone())
                .or_insert_with(|| line(&alias));
            return Ok(alias);
        }
        let alias = format!("$host{id}");
        if !self.imports.iter().any(|(old, _)| *old == id) {
            self.imports.push((id, line(&alias)));
        }
        Ok(alias)
    }
}

pub struct EmittedModule {
    pub js: String,
    pub declarations: String,
    pub export_arities: BTreeMap<String, usize>,
}

pub fn emit(source: Source, bindings: Bindings) -> Result<EmittedModule> {
    if source.charon_version != "0.1.343" || source.translated.preset != "Aeneas" {
        return Err("expected Charon 0.1.343 with the Aeneas LLBC preset".into());
    }
    let crate_ = source.translated;
    let mut module = Module {
        functions: crate_
            .fun_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        records: crate_
            .type_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        globals: crate_
            .global_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        traits: crate_
            .trait_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        trait_impls: crate_
            .trait_impls
            .into_iter()
            .flatten()
            .filter(|item| !item.is_null())
            .collect(),
        bindings,
        callbacks: BTreeSet::new(),
    };
    if let Some(root) = &module.bindings.dependency_root {
        let parts = root.split("::").collect::<Vec<_>>();
        if parts.len() < 2
            || parts.iter().any(|p| identifier(p).is_err())
            || matches!(parts[0], "alloc" | "core" | "std" | "crate")
            || source.has_errors
            || !module.bindings.imports.is_empty()
            || module
                .functions
                .values()
                .filter(|d| module.is_dependency_root(d))
                .count()
                != 1
        {
            return Err(
                "expected one public, structured dependency root without host imports".into(),
            );
        }
    }
    if module.bindings.fixed_arrays {
        // Array references must stay materialized across indexing and stores.
        if module.bindings.compact_locals || module.bindings.readable_locals {
            return Err("fixed arrays require materialized locals".into());
        }
        module.bindings.owned_collections = true;
    }
    module.callbacks = callbacks::targets(&module.functions);
    // A crate whose own functions take or return `String` or `Vec`, or export
    // a `&str` parameter, gets the owned collection subset without asking.
    // Crates without them keep the default subset and its exact output.
    if !module.bindings.owned_collections && module.uses_collections() {
        module.bindings.owned_collections = true;
    }
    module.emit()
}

/// The iterators a `for` loop over a range drives; see `Module::range_iter`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RangeIter {
    Range,
    Inclusive,
    Rev,
    RevInclusive,
    StepBy,
    Slice,
    /// `str::chars()`: `{ text, index }` over UTF-16 code units.
    Chars,
    /// `.enumerate()` of any of the others: `{ inner, count }`.
    Enumerate(Inner),
}

/// The iterator inside an `Enumerate`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Inner {
    Range,
    Inclusive,
    Rev,
    RevInclusive,
    StepBy,
    Slice,
    Chars,
}

impl From<Inner> for RangeIter {
    fn from(inner: Inner) -> Self {
        match inner {
            Inner::Range => Self::Range,
            Inner::Inclusive => Self::Inclusive,
            Inner::Rev => Self::Rev,
            Inner::RevInclusive => Self::RevInclusive,
            Inner::StepBy => Self::StepBy,
            Inner::Slice => Self::Slice,
            Inner::Chars => Self::Chars,
        }
    }
}

impl RangeIter {
    fn inner(self) -> Option<Inner> {
        Some(match self {
            Self::Range => Inner::Range,
            Self::Inclusive => Inner::Inclusive,
            Self::Rev => Inner::Rev,
            Self::RevInclusive => Inner::RevInclusive,
            Self::StepBy => Inner::StepBy,
            Self::Slice => Inner::Slice,
            Self::Chars => Inner::Chars,
            Self::Enumerate(_) => return None,
        })
    }

    /// The helper and function that advance this iterator.
    fn next(self) -> (Helper, &'static str) {
        let inner = match self {
            Self::Enumerate(_) => return (Helper::Enumerate, "$enumerate_next"),
            other => other.inner().expect("not enumerate"),
        };
        match inner {
            Inner::Range => (Helper::Range, "$range_next"),
            Inner::Inclusive => (Helper::RangeInclusive, "$range_inclusive_next"),
            Inner::Rev => (Helper::RangeBack, "$range_next_back"),
            Inner::RevInclusive => (Helper::RangeInclusiveBack, "$range_inclusive_next_back"),
            Inner::StepBy => (Helper::StepBy, "$step_by_next"),
            Inner::Slice => (Helper::SliceIter, "$slice_next"),
            Inner::Chars => (Helper::Chars, "$chars_next"),
        }
    }
}

impl Module {
    // A dependency extraction is an explicit module, separate from local
    // code. Only structured definitions from the selected crate are linked.
    fn emits_function(&self, decl: &Declaration) -> bool {
        let meta = &decl.item_meta;
        if meta.is_extern {
            return false;
        }
        match &self.bindings.dependency_root {
            None => meta.is_local,
            Some(path) => {
                !meta.is_local
                    && decl.body.get("Structured").is_some()
                    && meta.name.first().and_then(PathPart::ident) == path.split("::").next()
            }
        }
    }

    fn is_dependency_root(&self, decl: &Declaration) -> bool {
        self.emits_function(decl)
            && decl.item_meta.attr_info.public
            && decl.src == "Normal"
            && self.bindings.dependency_root.as_ref().is_some_and(|path| {
                decl.item_meta
                    .name
                    .iter()
                    .map(PathPart::ident)
                    .eq(path.split("::").map(Some))
            })
    }

    /// Whether a local function's signature or locals name `String` or
    /// `Vec`, or a public one takes `&str` or a non-byte slice.
    fn uses_collections(&self) -> bool {
        self.functions
            .values()
            .filter(|d| self.emits_function(d))
            .any(|decl| {
                let Ok(signature) = decode::<Signature>(&decl.signature) else {
                    return false;
                };
                signature
                    .inputs
                    .iter()
                    .chain([&signature.output])
                    .any(|ty| self.names_collection(ty.get(), 8))
                    || decl.item_meta.attr_info.public
                        && signature.inputs.iter().any(|ty| {
                            ty.get().borrowed_str()
                                || matches!(ty.get(), Type::Ref(_, base, Mutability::Shared)
                                    if matches!(base.get(), Type::Slice(item, _)
                                        if !item.get().unsigned("U8")))
                        })
                    || matches!(decode(&decl.body), Ok(Body::Structured(body))
                        if body.locals.locals.iter().any(|local| self.names_collection(local.ty.get(), 8)))
            })
    }

    /// A closure state whose captures need no cleanup: dropping it is a no-op.
    fn dropless_closure(&self, ty: &Type) -> bool {
        matches!(ty, Type::Adt(adt) if self.closure_state(adt) && self.fields(adt).is_ok())
    }

    /// The state struct Charon generates for a closure.
    pub(super) fn closure_state(&self, adt: &Adt) -> bool {
        adt.builtin.is_none()
            && self.records.get(&adt.id).is_some_and(|decl| {
                decl.item_meta.is_local && decl.item_meta.name.last().is_some_and(PathPart::closure)
            })
    }

    /// A value a closure can hold as JS: a scalar or a shared borrow of one
    /// (the borrow freezes it), a record or a borrow of one (the JS object,
    /// as for `&mut` record arguments), arrays and slices of scalars, and
    /// text. A `&mut` scalar would need a cell, so it is refused.
    fn closure_capture(&self, ty: &Type) -> bool {
        let record = |ty: &Type| matches!(ty, Type::Adt(adt) if self.fields(adt).is_ok());
        let scalars = |ty: &Type| {
            matches!(ty, Type::Array(item, ..) | Type::Slice(item, _)
                if !matches!(item.get(), Type::Ref(..)) && Self::copy_scalar(item.get()))
        };
        Self::copy_scalar(ty)
            || record(ty)
            || ty.borrowed_str()
            || match ty {
                Type::Ref(_, base, Mutability::Shared) => {
                    record(base.get()) || scalars(base.get()) || self.owned_type(base.get()).is_ok()
                }
                Type::Ref(_, base, Mutability::Mut) => record(base.get()) || Self::scalar_cell(ty),
                _ => false,
            }
    }

    /// `&mut T` for a scalar `T`: a JS `{ get, set }` cell over the place.
    fn scalar_cell(ty: &Type) -> bool {
        matches!(ty, Type::Ref(_, base, Mutability::Mut)
            if !matches!(base.get(), Type::Ref(..)) && Self::copy_scalar(base.get()))
    }

    /// `&[T]` for a scalar `T`.
    fn scalar_slice_ref(ty: &Type) -> bool {
        matches!(ty, Type::Ref(_, base, Mutability::Shared)
            if matches!(base.get(), Type::Slice(item, _)
                if !matches!(item.get(), Type::Ref(..)) && Self::copy_scalar(item.get())))
    }

    /// `&Vec<T>` for a scalar `T`.
    fn scalar_vec_ref(&self, ty: &Type) -> bool {
        matches!(ty, Type::Ref(_, base, Mutability::Shared)
        if matches!(base.get(), Type::Adt(vec) if self.std_type(vec, "alloc", "vec", "Vec")
            && matches!(vec.generics.get("types").map(Vec::as_slice), Some([item])
                if decode::<Untagged<Type>>(item).is_ok_and(|item| {
                    !matches!(item.get(), Type::Ref(..)) && Self::copy_scalar(item.get())
                }))))
    }

    fn mut_string(&self, ty: &Type) -> bool {
        self.bindings.owned_collections
            && matches!(ty, Type::Ref(_, base, Mutability::Mut) if self.is_string(base.get()))
    }

    fn names_collection(&self, ty: &Type, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        match ty {
            Type::Ref(_, inner, _) => self.names_collection(inner.get(), depth - 1),
            Type::Adt(adt) => {
                self.std_type(adt, "alloc", "string", "String")
                    || self.std_type(adt, "alloc", "vec", "Vec")
                    || adt.generics.get("types").is_some_and(|items| {
                        items.iter().any(|item| {
                            decode::<Untagged<Type>>(item)
                                .is_ok_and(|item| self.names_collection(item.get(), depth - 1))
                        })
                    })
            }
            _ => false,
        }
    }

    /// `Range<T>` (`Some(false)`) or `RangeInclusive<T>` (`Some(true)`) of
    /// `u32` or `i32`. Ranges are private JS objects `{ start, end }`, plus
    /// `exhausted` for inclusive ranges; they never cross the boundary.
    fn range_kind(&self, ty: &Type) -> Option<bool> {
        let Type::Adt(adt) = ty else { return None };
        let decl = self.records.get(&adt.id)?;
        if decl.item_meta.is_local {
            return None;
        }
        let inclusive = match decl.item_meta.lang_item.as_deref() {
            Some("Range") => false,
            Some("RangeInclusiveStruct") => true,
            _ => return None,
        };
        let [element] = adt.generics.get("types").map(Vec::as_slice)? else {
            return None;
        };
        let element: Untagged<Type> = decode(element).ok()?;
        (element.get().word() || element.get().i32()).then_some(inclusive)
    }

    /// A range, `.rev()` / `.step_by(n)` of one, or `slice::Iter` over
    /// scalars: the iterators a `for` loop can drive. Range adapters share
    /// the range's JS object; a slice iterator is `{ array, index }`.
    fn range_iter(&self, ty: &Type) -> Option<RangeIter> {
        if let Some(inclusive) = self.range_kind(ty) {
            return Some(if inclusive {
                RangeIter::Inclusive
            } else {
                RangeIter::Range
            });
        }
        let Type::Adt(adt) = ty else { return None };
        let decl = self.records.get(&adt.id)?;
        if decl.item_meta.is_local {
            return None;
        }
        let path: Vec<_> = decl
            .item_meta
            .name
            .iter()
            .filter_map(PathPart::ident)
            .collect();
        if path == ["core", "str", "iter", "Chars"] {
            return Some(RangeIter::Chars);
        }
        let [inner] = adt.generics.get("types").map(Vec::as_slice)? else {
            return None;
        };
        let inner: Untagged<Type> = decode(inner).ok()?;
        if path == ["core", "iter", "adapters", "enumerate", "Enumerate"] {
            return self
                .range_iter(inner.get())?
                .inner()
                .map(RangeIter::Enumerate);
        }
        if path == ["core", "slice", "iter", "Iter"] {
            return ((!matches!(inner.get(), Type::Ref(..)) && Self::copy_scalar(inner.get()))
                || self.bindings.fixed_arrays && inner.get().fixed().is_some())
            .then_some(RangeIter::Slice);
        }
        let inclusive = self.range_kind(inner.get())?;
        match (path.as_slice(), inclusive) {
            (["core", "iter", "adapters", "rev", "Rev"], false) => Some(RangeIter::Rev),
            (["core", "iter", "adapters", "rev", "Rev"], true) => Some(RangeIter::RevInclusive),
            (["core", "iter", "adapters", "step_by", "StepBy"], false) => Some(RangeIter::StepBy),
            _ => None,
        }
    }

    /// Whether a local function takes an `f64`, so the module may need `$f64`.
    fn has_f64_inputs(&self) -> bool {
        self.functions
            .values()
            .filter(|d| d.item_meta.is_local && !d.item_meta.is_extern)
            .any(|decl| {
                decode::<Signature>(&decl.signature)
                    .is_ok_and(|signature| signature.inputs.iter().any(|ty| ty.get().f64()))
            })
    }

    fn function_name(&self, decl: &Declaration) -> Result<String> {
        if !self.bindings.compact_locals {
            // `$f64` is also the f64 argument guard. When a crate needs both,
            // the function with id 64 takes another name; every other module
            // keeps its established bytes.
            return Ok(
                if decl.def_id.to_string() == "64" && self.has_f64_inputs() {
                    "$f64$".to_owned()
                } else {
                    format!("$f{}", decl.def_id)
                },
            );
        }
        let name = short_name(&decl.item_meta)?;
        let shared = self.functions.values().any(|other| {
            other.def_id != decl.def_id
                && other.item_meta.is_local
                && !other.item_meta.is_extern
                && other.item_meta.name.last().and_then(PathPart::ident) == Some(name)
        });
        // Rust identifiers cannot contain $, so these names cannot shadow
        // parameters or collide with names disambiguated with an ID suffix.
        Ok(if shared {
            format!("$rust_{name}${}", decl.def_id)
        } else {
            format!("$rust_{name}")
        })
    }

    fn fields(&self, adt: &Adt) -> Result<Vec<String>> {
        // A closure's state is a local struct of its captures. Borrowed
        // captures give it lifetime parameters and outlives bounds, which
        // have no JS meaning.
        let closure = self.closure_state(adt);
        let generic = |generics: &Generics| {
            generics.iter().any(|(key, args)| {
                !args.is_empty() && !(closure && matches!(key.as_str(), "regions" | "outlives"))
            })
        };
        if adt.builtin.is_some() || generic(&adt.generics) {
            return Err("only non-generic named records are supported".into());
        }
        let decl = lookup(&self.records, adt.id, "record")?;
        if !decl.item_meta.is_local {
            return Err("only local structs are supported".into());
        }
        if generic(&decl.generics) {
            return Err("only non-generic named records are supported".into());
        }
        let RecordKind::Struct(fields) = decode(&decl.kind)?;
        fields
            .into_iter()
            .map(|field| {
                let ty = field.ty.get();
                if self.bindings.owned_collections && field.name == "__proto__" {
                    return Err("unsupported record field __proto__".into());
                }
                if !(ty.unsigned("U32")
                    || ty.i32()
                    || ty.f64()
                    || ty.boolean()
                    || matches!(ty, Type::Adt(adt) if self.is_payload_enum(adt))
                    || (self.bindings.owned_collections && self.owned_type(ty).is_ok())
                    || (closure && self.closure_capture(ty)))
                {
                    return Err(if closure {
                        "closures may capture scalars, records, arrays, slices and text, or borrow them"
                    } else {
                        "record fields must be u32, i32, f64, bool or enums"
                    }
                    .into());
                }
                Ok(identifier(&field.name)?.to_owned())
            })
            .collect()
    }

    fn emit(&self) -> Result<EmittedModule> {
        if let Some(root) = &self.bindings.scalar_core_root
            && self
                .functions
                .values()
                .filter(|d| {
                    d.item_meta.is_local
                        && !d.item_meta.is_extern
                        && d.src == "Normal"
                        && short_name(&d.item_meta).ok() == Some(root.as_str())
                })
                .count()
                != 1
        {
            return Err("scalar Core root must resolve uniquely".into());
        }
        let mut emission = Emission::default();
        let mut outputs = Vec::new();
        let mut declarations = Vec::new();
        let mut exports = Vec::new();
        let mut export_arities = BTreeMap::new();
        for decl in self.functions.values().filter(|d| self.emits_function(d)) {
            // Every read of a literal `const` inlines it (`const_item`).
            if matches!(const_literal(decl), Ok(Some(_))) {
                continue;
            }
            if self.bindings.owned_collections && decl.src.get("TraitImpl").is_some() {
                if decl.item_meta.name.last().is_some_and(PathPart::drop_glue) {
                    continue;
                }
                if !self.is_enum_try_from(decl)
                    && !self.is_enum_clone(decl)
                    && !self.is_closure_method(decl)
                {
                    return Err(
                        "trait implementations are outside the owned collection subset".into(),
                    );
                }
            }
            let name = short_name(&decl.item_meta)?;
            let export = if (self.bindings.dependency_root.is_none()
                || self.is_dependency_root(decl))
                && decl.item_meta.attr_info.public
                && decl.src == "Normal"
                && self
                    .bindings
                    .export_only
                    .as_ref()
                    .is_none_or(|names| names.iter().any(|item| item == name))
            {
                let export =
                    identifier(self.bindings.exports.get(name).map_or(name, String::as_str))?;
                let arity = decode::<Signature>(&decl.signature)?.inputs.len();
                if export_arities.insert(export.to_owned(), arity).is_some() {
                    return Err(format!("duplicate JS export {export:?}"));
                }
                exports.push(format!("{} as {export}", self.function_name(decl)?));
                Some(export)
            } else {
                None
            };
            let callback = self.callbacks.contains(&decl.def_id);
            if callback {
                self.check_callback_target(decl)
                    .map_err(|err| format!("{name}: {err}"))?;
            }
            let (code, typing) = FunctionEmitter::new(self, &mut emission, decl)
                .and_then(|mut emitter| emitter.emit(export, callback))
                .map_err(|err| format!("{name}: {err}"))?;
            if self.bindings.fixed_arrays
                && decl.src.get("GlobalInitializer").is_some()
                && decode::<Signature>(&decl.signature)?
                    .output
                    .get()
                    .array_value()
            {
                outputs.push(format!("let $cache{};", decl.def_id));
            }
            outputs.push(code);
            if let Some(typing) = typing {
                declarations.push(typing);
            }
        }
        if exports.is_empty() {
            return Err("module has no supported public functions".into());
        }
        // Text helpers print as one combined block, whose bytes the pinned
        // legacy outputs fix, except in map modules and modules using another
        // string feature the Lean checker certifies: the Lean JS reader takes
        // `$text` alone, so those print only the parts they use.
        let text_parts = [Helper::Text, Helper::TextList, Helper::Utf8, Helper::Remove];
        if !emission.split_text
            && !emission.helpers.contains(&Helper::TextMap)
            && text_parts
                .iter()
                .any(|part| emission.helpers.contains(part))
        {
            for part in &text_parts {
                emission.helpers.remove(part);
            }
            emission.helpers.insert(Helper::TextBundle);
        }
        if emission.helpers.contains(&Helper::Scalar) {
            emission.helpers.remove(&Helper::ScalarAddShared);
        }
        if emission.helpers.contains(&Helper::TextMap) {
            declarations.insert(0, "declare const $mapKind: unique symbol;".into());
        }
        let code = emission
            .imports
            .into_iter()
            .map(|(_, value)| value)
            .chain(emission.stable_imports.into_values())
            .chain(
                emission
                    .helpers
                    .into_iter()
                    .map(|helper| helper.source().into()),
            )
            .chain(emission.owned_guards.into_values())
            .chain(outputs)
            .chain([format!("export {{ {} }};", exports.join(", "))])
            .collect::<Vec<_>>()
            .join("\n\n");
        Ok(EmittedModule {
            js: format!("{BANNER}{code}\n"),
            declarations: format!("{BANNER}{}\n", declarations.join("\n")),
            export_arities,
        })
    }
}

struct FunctionEmitter<'a> {
    module: &'a Module,
    emission: &'a mut Emission,
    decl: &'a Declaration,
    loop_depth: usize,
    names: BTreeMap<Id, String>,
    copies: BTreeMap<Id, Id>,
    literals: BTreeMap<Id, String>,
    uses: BTreeMap<Id, usize>,
    discarded: BTreeSet<Id>,
    unit_return: bool,
    expressions: BTreeMap<Id, String>,
    /// Auto-borrowed String receivers: the place to read and to write.
    /// JS strings are immutable, so the only uses are receivers of
    /// `push_str`, `+=` and `clear`, which reassign the place.
    text_targets: BTreeMap<Id, (String, String)>,
    /// Whether the body sorts a numeric slice (`alloc::slice::sort`).
    sorts: bool,
    /// `&mut String` borrows of a local passed to one call: the borrow that
    /// reaches the call, and the cell to copy back into the local after it.
    cell_copies: BTreeMap<Id, (String, String)>,
    /// Reads and writes of each local, borrow metadata aside (`cell_copy_call`).
    place_uses: BTreeMap<Id, usize>,
}

fn count_places(node: &Value, counts: &mut BTreeMap<Id, usize>, compact: bool) {
    match node {
        Value::Object(fields) => {
            if let Some(id) = fields.get("Local").and_then(Value::as_u64)
                && let Ok(id) = Id::try_from(id)
            {
                *counts.entry(id).or_default() += 1;
            }
            for (key, value) in fields {
                // Borrow metadata and borrow-checker markers have no emitted read.
                if !(compact
                    && matches!(key.as_str(), "ptr_metadata" | "Borrowck" | "PlaceMention"))
                {
                    count_places(value, counts, compact);
                }
            }
        }
        Value::Array(items) => {
            for value in items {
                count_places(value, counts, compact);
            }
        }
        _ => {}
    }
}

fn ignored(statement: &StatementKind) -> bool {
    matches!(
        statement,
        StatementKind::StorageLive(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::StorageDead(_)
            | StatementKind::Borrowck(Borrowck::FakeRead(_))
    )
}

fn operand_reads(operand: &Operand, id: Id) -> bool {
    matches!(operand, Operand::Copy(place, _) | Operand::Move(place)
        if matches!(place.kind, PlaceKind::Local(local) if local == id))
}

fn borrowed_local(place: &Place) -> Option<Id> {
    match &place.kind {
        PlaceKind::Local(source) => Some(*source),
        PlaceKind::Projection(base, Projection::Deref) => match base.kind {
            PlaceKind::Local(source) => Some(source),
            _ => None,
        },
        _ => None,
    }
}

fn direct_read(value: &Rvalue, id: Id) -> bool {
    match value {
        Rvalue::Use(operand, _) | Rvalue::UnaryOp(_, operand) => operand_reads(operand, id),
        Rvalue::BinaryOp(_, left, right) => operand_reads(left, id) || operand_reads(right, id),
        Rvalue::Aggregate(_, args) => args.iter().any(|arg| operand_reads(arg, id)),
        _ => false,
    }
}

impl<'a> FunctionEmitter<'a> {
    fn new(module: &'a Module, emission: &'a mut Emission, decl: &'a Declaration) -> Result<Self> {
        if ["types", "const_generics", "trait_clauses"]
            .iter()
            .any(|key| decl.generics.get(*key).is_some_and(|args| !args.is_empty()))
        {
            return Err("generic functions are outside the subset".into());
        }
        Ok(Self {
            module,
            emission,
            decl,
            loop_depth: 0,
            names: BTreeMap::new(),
            copies: BTreeMap::new(),
            literals: BTreeMap::new(),
            uses: BTreeMap::new(),
            discarded: BTreeSet::new(),
            unit_return: false,
            expressions: BTreeMap::new(),
            text_targets: BTreeMap::new(),
            sorts: false,
            cell_copies: BTreeMap::new(),
            place_uses: BTreeMap::new(),
        })
    }

    fn local(&self, id: Id) -> String {
        if let Some(expression) = self.expressions.get(&id) {
            return expression.clone();
        }
        let id = self.copies.get(&id).copied().unwrap_or(id);
        if let Some(literal) = self.literals.get(&id) {
            return literal.clone();
        }
        self.names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("v{id}"))
    }

    // Only substitute a single-use unnamed copy or literal in the same
    // block. A jump, a call before the read, or a write to the source ends
    // the search. Holding the JS reference to a borrowed local is a copy,
    // whereas reading a field must stay at its original position.
    fn coalesce(&mut self, dest: &Place, value: &Rvalue, rhs: &str, rest: &[Statement]) -> bool {
        let PlaceKind::Local(temp) = dest.kind else {
            return false;
        };
        if temp == 0 || self.names.contains_key(&temp) || self.uses.get(&temp) != Some(&2) {
            return false;
        }
        let compact = self.module.bindings.compact_locals;
        let source = match value {
            Rvalue::Use(Operand::Const(_), _) if compact => None,
            Rvalue::UnaryOp(UnaryOp::Cast(target), operand)
                if !identity_cast(target, operand.ty()) =>
            {
                return false;
            }
            Rvalue::Use(Operand::Copy(place, _) | Operand::Move(place), _)
            | Rvalue::UnaryOp(UnaryOp::Cast(_), Operand::Copy(place, _) | Operand::Move(place)) => {
                let PlaceKind::Local(source) = place.kind else {
                    return false;
                };
                Some(source)
            }
            Rvalue::Ref(borrow)
                if compact
                    && matches!(borrow.place.kind, PlaceKind::Global(_))
                    && borrow.place.ty.get().builtin("Str") =>
            {
                None
            }
            Rvalue::Ref(borrow)
                if compact
                    || (dest.ty.get().borrowed_bytes()
                        && matches!(
                            borrow.place.kind,
                            PlaceKind::Projection(_, Projection::Deref)
                        )) =>
            {
                let Some(source) = borrowed_local(&borrow.place) else {
                    return false;
                };
                Some(source)
            }
            _ => return false,
        };
        let source = source.map(|id| self.copies.get(&id).copied().unwrap_or(id));
        if source.is_some_and(|id| id == temp || self.expressions.contains_key(&id)) {
            return false;
        }
        for statement in rest {
            if ignored(&statement.kind) {
                continue;
            }
            let reads = match &statement.kind {
                StatementKind::Assign(dest, value) => {
                    let reborrow = compact
                        && matches!(value, Rvalue::Ref(borrow)
                        if borrowed_local(&borrow.place) == Some(temp));
                    if reborrow || direct_read(value, temp) {
                        true
                    } else if matches!(dest.kind, PlaceKind::Local(id) if Some(id) != source && id != temp)
                    {
                        continue;
                    } else {
                        false
                    }
                }
                StatementKind::Call(call) => {
                    let reads = call.call.args.iter().any(|arg| operand_reads(arg, temp));
                    // A call can mutate the object a local refers to, but it
                    // cannot replace the caller's lexical binding.
                    if compact
                        && !reads
                        && matches!(call.dest.kind, PlaceKind::Local(id) if Some(id) != source && id != temp)
                    {
                        continue;
                    }
                    reads
                }
                StatementKind::Switch(switch) => {
                    matches!(&switch.data.scrutinee, Scrutinee::Value(condition) if operand_reads(condition, temp))
                }
                _ => false,
            };
            if reads {
                if let Some(source) = source {
                    self.copies.insert(temp, source);
                } else {
                    self.literals.insert(temp, rhs.to_owned());
                }
            }
            return reads;
        }
        false
    }

    fn place(&self, place: &Place, writing: bool) -> Result<String> {
        match &place.kind {
            PlaceKind::Local(id) => Ok(self.local(*id)),
            PlaceKind::Global(global) if !writing => {
                let global = lookup(&self.module.globals, global.id, "global")?;
                let ty: Untagged<Type> = decode(&global.ty)?;
                if global.global_kind == "AnonConst" && ty.get().builtin("Str") {
                    let value: Untagged<Constant> = decode(&global.value)?;
                    constant(value.get())
                } else if global.global_kind == "NamedConst" {
                    self.const_item(global, ty.get(), place.ty.get())
                } else {
                    Err("only literal string globals and scalar const items are supported".into())
                }
            }
            PlaceKind::Projection(base, Projection::Deref)
                if self.module.mut_string(base.ty.get()) =>
            {
                Ok(format!("{}.value", self.place(base, false)?))
            }
            PlaceKind::Projection(base, Projection::Deref)
                if !writing && Module::scalar_cell(base.ty.get()) =>
            {
                Ok(format!("{}.get()", self.place(base, false)?))
            }
            PlaceKind::Projection(base, Projection::Deref)
                if !writing && matches!(base.ty.get(), Type::Ref(..)) =>
            {
                self.place(base, false)
            }
            PlaceKind::Projection(base, Projection::Field(Some(SOME_TAG), 0))
                if !writing
                    && (self.module.bindings.owned_collections
                        || self.module.scalar_option(base.ty.get()))
                    && matches!(base.ty.get(), Type::Adt(adt) if self.module.is_option(adt)) =>
            {
                Ok(format!("{}.{PAYLOAD}", self.place(base, false)?))
            }
            PlaceKind::Projection(base, Projection::Field(Some(variant), 0))
                if !writing
                    && matches!(base.ty.get(), Type::Adt(flow) if self.module.try_flow(flow)) =>
            {
                self.flow_field(base, *variant)
            }
            PlaceKind::Projection(base, Projection::Field(Some(variant), 0))
                if !writing
                    && let Type::Adt(result) = base.ty.get()
                    && self.module.owned_result(result) =>
            {
                let key = match *variant {
                    try_from::OK_TAG => owned::OK_KEY,
                    try_from::ERR_TAG => owned::ERR_KEY,
                    _ => return Err("invalid Result variant projection".into()),
                };
                Ok(format!("{}.{key}", self.place(base, false)?))
            }
            PlaceKind::Projection(base, Projection::Field(Some(variant), index))
                if !writing
                    && matches!(base.ty.get(), Type::Adt(adt) if self.module.is_payload_enum(adt)) =>
            {
                self.enum_field(base, *variant, *index)
            }
            PlaceKind::Projection(base, Projection::Field(Some(try_from::OK_TAG), 0))
                if !writing
                    && let Type::Adt(result) = base.ty.get()
                    && self.module.is_result(result) =>
            {
                let success = self.module.result_enum(result)?;
                if !matches!(place.ty.get(), Type::Adt(actual) if *actual == success) {
                    return Err("invalid Result success projection".into());
                }
                self.place(base, false)
            }
            // The `(&str, &str)` pair from `str::split_once` is a JS array.
            PlaceKind::Projection(base, Projection::Field(None, index @ (0 | 1)))
                if !writing
                    && matches!(base.ty.get(), Type::Adt(pair) if pair.builtin.as_deref() == Some("Tuple"))
                    && place.ty.get().borrowed_str() =>
            {
                Ok(format!("{}[{index}]", self.place(base, false)?))
            }
            PlaceKind::Projection(base, Projection::Field(None, index)) => {
                let Type::Adt(adt) = base.ty.get() else {
                    return Err("fields require a named record".into());
                };
                if !writing
                    && (self
                        .module
                        .tuple_arity(adt)
                        .is_ok_and(|arity| *index < arity)
                        || (Module::scalar_tuple(base.ty.get())
                            || self.owned_tuple(adt)
                            || self.module.bindings.fixed_arrays && fixed_arrays::zip_item(adt))
                            && adt
                                .generics
                                .get("types")
                                .is_some_and(|items| *index < items.len()))
                {
                    return Ok(format!("{}[{index}]", self.place(base, false)?));
                }
                let fields = self.module.fields(adt)?;
                let field = fields
                    .get(*index)
                    .ok_or_else(|| format!("unknown field {index}"))?;
                Ok(format!("{}.{field}", self.place(base, false)?))
            }
            _ => Err(format!(
                "unsupported {} place",
                if writing { "write" } else { "read" }
            )),
        }
    }

    /// A scalar `const` item. Rust evaluates its initializer at compile time,
    /// so it cannot panic or depend on program state: a literal initializer
    /// is inlined, and any other calls the emitted initializer, which is pure.
    fn const_item(&self, global: &GlobalDeclaration, ty: &Type, place_ty: &Type) -> Result<String> {
        if !((self.module.bindings.fixed_arrays && ty.array_value())
            || ty.unsigned("U8")
            || ty.unsigned("U32")
            || ty.unsigned("Usize")
            || ty.i32()
            || ty.f64()
            || ty.boolean())
        {
            return Err("const items must be u8, u32, usize, i32, f64 or bool".into());
        }
        if global.generics["types"]
            .as_array()
            .is_some_and(|t| !t.is_empty())
            || global.generics["const_generics"]
                .as_array()
                .is_some_and(|c| !c.is_empty())
        {
            return Err("generic const items are outside the subset".into());
        }
        let call = &global.value["Untagged"]["kind"]["Call"];
        let (Some(init), Some([])) = (
            call[0]["kind"]["Fun"].as_u64(),
            call[1].as_array().map(Vec::as_slice),
        ) else {
            return Err("const item initializer must be a local function".into());
        };
        let init = Id::try_from(init).map_err(|_| "invalid const item initializer")?;
        let decl = lookup(&self.module.functions, init, "const initializer")?;
        if place_ty.unsigned("U32") && primitive_u32_max(global, decl) {
            return Ok(u32::MAX.to_string());
        }
        if !self.module.emits_function(decl) || decl.src.get("GlobalInitializer").is_none() {
            return Err("const item initializer must be a local function".into());
        }
        // Evaluate a constant table once, then give each read its own copy.
        if self.module.bindings.fixed_arrays && ty.array_value() {
            let copy = if ty.fixed().is_some() {
                "slice()"
            } else {
                "map(row => row.slice())"
            };
            return Ok(format!(
                "($cache{init} ??= {}()).{copy}",
                self.module.function_name(decl)?
            ));
        }
        match const_literal(decl)? {
            Some(literal) => Ok(literal),
            None => Ok(format!("{}()", self.module.function_name(decl)?)),
        }
    }

    fn operand(&self, operand: &Operand) -> Result<String> {
        match operand {
            Operand::Const(value) => constant(value.get()),
            Operand::Move(Place {
                kind: PlaceKind::Local(temp),
                ..
            }) if self.text_targets.contains_key(temp) => {
                Err("a `&mut String` can only receive push, push_str, += or clear".into())
            }
            Operand::Move(place) => self.place(place, false),
            Operand::Read(place) if matches!(place.kind, PlaceKind::Global(_)) => {
                self.place(place, false)
            }
            Operand::Read(_) => Err("only const items can be read".into()),
            Operand::Copy(place, _) => {
                let ty = place.ty.get();
                if self.module.bindings.fixed_arrays {
                    if let Some(layout) = ty.fixed() {
                        let array = self.place(place, false)?;
                        // Both plain arrays and Uint32Array copy on slice.
                        // A byte array can be a Node Buffer whose slice aliases.
                        return Ok(if layout.byte {
                            format!("Array.from({array})")
                        } else {
                            format!("{array}.slice()")
                        });
                    }
                    if matches!(ty, Type::Ref(_, base, Mutability::Shared)
                        if base.get().fixed().is_some() || base.get().blocks().is_some())
                    {
                        return self.place(place, false);
                    }
                }
                if !(ty.unsigned("U32")
                    || ty.unsigned("Usize")
                    || ty.unsigned("U8")
                    || ty.unsigned("U64")
                    || ty.i32()
                    || ty.f64()
                    || ty.boolean()
                    || ty.char_()
                    // A JS function reference is immutable, like the fn pointer it lowers.
                    || matches!(ty, Type::FnPtr(_))
                    || matches!(ty, Type::Adt(adt) if self.module.u32_variants(adt).is_ok()
                        || self.module.is_payload_enum(adt)
                        || (!self.module.bindings.owned_collections && self.module.owned_result(adt)))
                    || (!self.module.bindings.owned_collections && ty.unit())
                    // A shared borrow of a scalar, or of an array or slice of
                    // scalars, freezes what it points at, so copies may share it.
                    || matches!(ty, Type::Ref(_, base, Mutability::Shared)
                        if Module::copy_scalar(base.get())
                            || matches!(base.get(), Type::Array(item, ..) | Type::Slice(item, _)
                                if !matches!(item.get(), Type::Ref(..)) && Module::copy_scalar(item.get())))
                    || (self.module.bindings.owned_collections
                        && matches!(ty, Type::Ref(_, base, Mutability::Shared)
                            if base.get().builtin("Str") || self.module.owned_type(base.get()).is_ok())))
                {
                    return Err("copies of non-scalar places are outside the subset".into());
                }
                self.place(place, false)
            }
        }
    }

    fn operands(&self, operands: &[Operand]) -> Result<Vec<String>> {
        operands
            .iter()
            .map(|operand| self.operand(operand))
            .collect()
    }

    fn value(&mut self, value: &Rvalue, target: &Type) -> Result<String> {
        let module = self.module;
        match value {
            Rvalue::Use(value, _) => self.operand(value),
            Rvalue::BinaryOp(op @ (BinaryOp::Eq | BinaryOp::Ne), left, right) => {
                let both_u32 = left.ty().word() && right.ty().word();
                let both_u8 = left.ty().unsigned("U8") && right.ty().unsigned("U8");
                let both_u64 = left.ty().unsigned("U64") && right.ty().unsigned("U64");
                let both_bool = left.ty().boolean() && right.ty().boolean();
                let both_i32 = left.ty().i32() && right.ty().i32();
                let both_f64 = left.ty().f64() && right.ty().f64();
                let both_char = left.ty().char_() && right.ty().char_();
                if !target.boolean()
                    || !(both_u32
                        || both_u8
                        || both_u64
                        || both_bool
                        || both_i32
                        || both_f64
                        || both_char)
                {
                    return Err(
                        "equality requires matching u8, u32, u64, i32, f64 or bool operands and a bool result"
                            .into(),
                    );
                }
                let operator = if matches!(op, BinaryOp::Eq) {
                    STRICT_EQ
                } else {
                    STRICT_NE
                };
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                Ok(format!("{left} {operator} {right}"))
            }
            Rvalue::BinaryOp(BinaryOp::Lt, left, right)
                if left.ty().unsigned("Usize")
                    && right.ty().unsigned("Usize")
                    && target.boolean() =>
            {
                Ok(format!(
                    "{} < {}",
                    self.operand(left)?,
                    self.operand(right)?
                ))
            }
            // Unsigned values are exact integer Numbers, so JavaScript's
            // relational operators order them as Rust does (proof/ScalarCompare.lean).
            // u32 `<` and `>` keep the Lean-generated `$lt`/`$gt` helpers.
            Rvalue::BinaryOp(
                op @ (BinaryOp::Lt | BinaryOp::Le | BinaryOp::Ge | BinaryOp::Gt),
                left,
                right,
            ) if target.boolean()
                && (["U8", "U32", "U64", "Usize"]
                    .into_iter()
                    .any(|width| left.ty().unsigned(width) && right.ty().unsigned(width))
                    || left.ty().char_() && right.ty().char_())
                && !(matches!(op, BinaryOp::Lt | BinaryOp::Gt) && left.ty().unsigned("U32")) =>
            {
                if self.module.bindings.checked_add_only {
                    return Err("add-only runtime requested for a non-add scalar operation".into());
                }
                let operator = match op {
                    BinaryOp::Lt => "<",
                    BinaryOp::Le => "<=",
                    BinaryOp::Ge => ">=",
                    _ => ">",
                };
                Ok(format!(
                    "({} {operator} {})",
                    self.operand(left)?,
                    self.operand(right)?
                ))
            }
            Rvalue::BinaryOp(
                op @ (BinaryOp::BitAnd
                | BinaryOp::BitOr
                | BinaryOp::BitXor
                | BinaryOp::Shl(_)
                | BinaryOp::Shr(_)),
                left,
                right,
            ) => self.bitwise(op, left, right, target),
            Rvalue::BinaryOp(
                op @ (BinaryOp::Mul(Overflow::Panic)
                | BinaryOp::Div(Overflow::Panic)
                | BinaryOp::Rem(Overflow::Panic)),
                left,
                right,
            ) if target.word() && left.ty().word() && right.ty().word() => {
                if self.module.bindings.checked_add_only {
                    return Err("add-only runtime requested for a non-add scalar operation".into());
                }
                let helper = match op {
                    BinaryOp::Mul(_) => "$u32_mul",
                    BinaryOp::Div(_) => "$u32_div",
                    _ => "$u32_rem",
                };
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                self.emission.helpers.insert(Helper::U32Ops);
                Ok(format!("{helper}({left}, {right})"))
            }
            // Checked `u8` `+ - * / %`. On bytes, `u32` subtraction, division and
            // remainder panic exactly when the `u8` ones do, so they reuse the
            // checked `u32` helpers.
            Rvalue::BinaryOp(
                op @ (BinaryOp::Add(Overflow::Panic)
                | BinaryOp::Sub(Overflow::Panic)
                | BinaryOp::Mul(Overflow::Panic)
                | BinaryOp::Div(Overflow::Panic)
                | BinaryOp::Rem(Overflow::Panic)),
                left,
                right,
            ) if target.unsigned("U8") && left.ty().unsigned("U8") && right.ty().unsigned("U8") => {
                if self.module.bindings.checked_add_only {
                    return Err("add-only runtime requested for a non-add scalar operation".into());
                }
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                Ok(match op {
                    BinaryOp::Add(_) => {
                        self.emission.helpers.insert(Helper::U8Add);
                        format!("$u8_add({left}, {right})")
                    }
                    BinaryOp::Sub(_) => {
                        self.emission.helpers.insert(Helper::Scalar);
                        format!("$sub({left}, {right})")
                    }
                    BinaryOp::Mul(_) => {
                        self.emission.helpers.insert(Helper::U32Ops);
                        self.emission.helpers.insert(Helper::U8Mul);
                        format!("$u8_mul({left}, {right})")
                    }
                    BinaryOp::Div(_) => {
                        self.emission.helpers.insert(Helper::U32Ops);
                        format!("$u32_div({left}, {right})")
                    }
                    _ => {
                        self.emission.helpers.insert(Helper::U32Ops);
                        format!("$u32_rem({left}, {right})")
                    }
                })
            }
            // Checked `u64` `+` and `-` on BigInts.
            Rvalue::BinaryOp(
                op @ (BinaryOp::Add(Overflow::Panic) | BinaryOp::Sub(Overflow::Panic)),
                left,
                right,
            ) if target.unsigned("U64")
                && left.ty().unsigned("U64")
                && right.ty().unsigned("U64") =>
            {
                if self.module.bindings.checked_add_only {
                    return Err("add-only runtime requested for a non-add scalar operation".into());
                }
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                Ok(if matches!(op, BinaryOp::Add(_)) {
                    self.emission.helpers.insert(Helper::U64Add);
                    format!("$u64_add({left}, {right})")
                } else {
                    self.emission.helpers.insert(Helper::U64Sub);
                    format!("$u64_sub({left}, {right})")
                })
            }
            Rvalue::BinaryOp(op, left, right)
                if (left.ty().i32() && right.ty().i32())
                    || (left.ty().f64() && right.ty().f64()) =>
            {
                self.signed_or_float(op, left, right, target)
            }
            Rvalue::BinaryOp(op, left, right) => {
                if !left.ty().word() || !right.ty().word() {
                    return Err("unsupported rvalue: BinaryOp with non-u32 operands".into());
                }
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                let lowered = match op {
                    BinaryOp::Lt => "$lt",
                    BinaryOp::Gt => "$gt",
                    BinaryOp::Add(Overflow::Panic) if target.word() => CHECKED_U32_ADD,
                    BinaryOp::Sub(Overflow::Panic) if target.word() => "$sub",
                    _ => return Err("unsupported rvalue: BinaryOp".into()),
                };
                if self.module.bindings.checked_add_only {
                    if lowered != CHECKED_U32_ADD {
                        return Err(
                            "add-only runtime requested for a non-add scalar operation".into()
                        );
                    }
                    self.emission.helpers.insert(Helper::ScalarAdd);
                } else if self.module.bindings.readable_locals && lowered == CHECKED_U32_ADD {
                    self.emission.helpers.insert(Helper::ScalarAddShared);
                } else {
                    self.emission.helpers.insert(Helper::Scalar);
                }
                Ok(format!("{lowered}({left}, {right})"))
            }
            Rvalue::UnaryOp(UnaryOp::Cast(Type::Unsize(info)), operand @ Operand::Move(_))
                if module.bindings.owned_collections
                    && info
                        .pointer("/0/Untagged/Adt/builtin")
                        .and_then(Value::as_str)
                        == Some("Box")
                    && info.pointer("/1/Length").is_some()
                    && module.boxed_word_array(operand.ty())
                    && module.boxed_word_slice(target) =>
            {
                self.operand(operand)
            }
            Rvalue::UnaryOp(UnaryOp::Cast(ty), operand) if identity_cast(ty, operand.ty()) => {
                self.operand(operand)
            }
            Rvalue::UnaryOp(UnaryOp::Cast(Type::FnDefToFnPtr), Operand::Const(constant)) => {
                self.function_pointer(constant.get())
            }
            Rvalue::UnaryOp(UnaryOp::Cast(ty), operand)
                if converting_cast(ty, operand.ty(), "").is_some() =>
            {
                let value = self.operand(operand)?;
                let (code, helper) =
                    converting_cast(ty, operand.ty(), &value).ok_or("unsupported cast")?;
                if let Some(helper) = helper {
                    self.emission.helpers.insert(helper);
                }
                Ok(code)
            }
            Rvalue::UnaryOp(UnaryOp::Neg(Overflow::Panic), operand)
                if target.i32() && operand.ty().i32() =>
            {
                self.emission.helpers.insert(Helper::I32Ops);
                Ok(format!("$i32_checked(0 - {})", self.operand(operand)?))
            }
            Rvalue::UnaryOp(UnaryOp::Neg(Overflow::Wrap), operand)
                if target.f64() && operand.ty().f64() =>
            {
                Ok(format!("(-{})", self.operand(operand)?))
            }
            Rvalue::UnaryOp(UnaryOp::Not, operand)
                if target.unsigned("U32") && operand.ty().unsigned("U32") =>
            {
                Ok(format!("(~{} >>> 0)", self.operand(operand)?))
            }
            Rvalue::UnaryOp(UnaryOp::Not, operand) if target.i32() && operand.ty().i32() => {
                Ok(format!("(~{})", self.operand(operand)?))
            }
            Rvalue::UnaryOp(UnaryOp::Not, operand)
                if target.boolean() && operand.ty().boolean() =>
            {
                Ok(format!("!({})", self.operand(operand)?))
            }
            Rvalue::Discriminant(place) if target.unsigned("U32") => {
                let Type::Adt(adt) = place.ty.get() else {
                    return Err("expected an enum discriminant".into());
                };
                module.u32_variants(adt)?;
                self.place(place, false)
            }
            Rvalue::Ref(borrow) => {
                // Guards borrow the scrutinee shallowly so borrowck can stop
                // them from changing it. Only a `FakeRead` uses the result.
                if matches!(borrow.kind, BorrowKind::Shallow) {
                    return self.place(&borrow.place, false);
                }
                if let Type::Ref(_, base, mutability) = target {
                    let ty = base.get();
                    if module.bindings.fixed_arrays
                        && matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && *mutability == Mutability::Mut
                        && ty.fixed().is_some()
                    {
                        return self.place(&borrow.place, false);
                    }
                    if matches!(borrow.kind, BorrowKind::Shared)
                        && *mutability == Mutability::Shared
                        && (ty.builtin("Str")
                            || matches!(ty, Type::Array(..))
                            || module.bindings.fixed_arrays && ty.blocks().is_some()
                            || matches!(ty, Type::Slice(item, _)
                                if !matches!(item.get(), Type::Ref(..)) && Module::copy_scalar(item.get()))
                            || matches!(ty, Type::Adt(adt) if module.is_payload_enum(adt))
                            // A shared borrow freezes its place, so the value stands in for it.
                            || ((ty.unsigned("U32") || ty.boolean())
                                && matches!(&borrow.place.kind, PlaceKind::Projection(base, Projection::Field(Some(_), _))
                                    if matches!(base.ty.get(), Type::Adt(adt) if module.is_payload_enum(adt)))
                            // The same holds for any scalar: `&x` is `x` while the borrow lives.
                            || ty.unsigned("U8") || ty.word() || ty.i32() || ty.f64() || ty.boolean()))
                    {
                        return self.place(&borrow.place, false);
                    }
                    if matches!(borrow.kind, BorrowKind::Shared)
                        && target.borrowed_bytes()
                        && borrow.place.ty.get().byte_slice()
                        && let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind
                        && base.ty.get().borrowed_bytes()
                    {
                        return self.place(base, false);
                    }
                    if module.bindings.owned_collections
                        && module.owned_type(ty).is_ok()
                        && module.owned_type(borrow.place.ty.get()).is_ok()
                        && (matches!(borrow.kind, BorrowKind::Shared)
                            && *mutability == Mutability::Shared
                            || matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                                && *mutability == Mutability::Mut
                                && module.owned_reference(ty))
                    {
                        return self.place(&borrow.place, false);
                    }
                    // Charon reborrows the slice obtained via Vec::deref_mut.
                    // Keep the same array so sorting mutates the original vector.
                    if module.bindings.owned_collections
                        && matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && let Some(item) = Module::sortable_slice(target)
                        && let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind
                        && Module::sortable_slice(base.ty.get()) == Some(item)
                    {
                        return self.place(base, false);
                    }
                    // A mutable borrow of a range iterator passes its JS object,
                    // which `next` advances in place.
                    if matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && *mutability == Mutability::Mut
                        && (module.range_iter(ty).is_some()
                            || module.bindings.fixed_arrays && module.word_zip(ty))
                    {
                        match &borrow.place.kind {
                            PlaceKind::Local(_) => return self.place(&borrow.place, false),
                            PlaceKind::Projection(base, Projection::Deref)
                                if matches!(base.ty.get(), Type::Ref(_, inner, Mutability::Mut)
                                    if module.range_iter(inner.get()).is_some() || module.bindings.fixed_arrays && module.word_zip(inner.get())) =>
                            {
                                return self.place(base, false);
                            }
                            _ => {}
                        }
                    }
                    // A shared borrow of a local record passes the JS object: the
                    // accepted record fields have no interior mutability, so the
                    // callee cannot observe or cause a write through it.
                    let shared = matches!(borrow.kind, BorrowKind::Shared)
                        && *mutability == Mutability::Shared;
                    if (matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && *mutability == Mutability::Mut
                        || shared)
                        && let Type::Adt(adt) = ty
                        && (matches!(borrow.place.kind, PlaceKind::Local(_))
                            || shared && borrowed_local(&borrow.place).is_some())
                    {
                        module.fields(adt)?;
                        return self.place(&borrow.place, false);
                    }
                    // `&mut x` of a scalar is a cell over the place. Rust keeps
                    // the borrow exclusive, so reads and writes through the
                    // cell are the only accesses to `x` while it lives.
                    if matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && Module::scalar_cell(target)
                    {
                        if let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind
                            && Module::scalar_cell(base.ty.get())
                        {
                            return self.place(base, false);
                        }
                        let read = self.place(&borrow.place, false)?;
                        let write = self.place(&borrow.place, true)?;
                        return Ok(format!(
                            "{{ get: () => {read}, set: ($value) => {{ {write} = $value; }} }}"
                        ));
                    }
                }
                Err("unsupported rvalue: Ref".into())
            }
            Rvalue::Aggregate(shape, operands) => {
                let values = self.operands(operands)?;
                match shape {
                    Aggregate::Adt(adt, Some(variant), None) if module.owned_result(adt) => {
                        if !matches!(target, Type::Adt(target) if target == adt) {
                            return Err("invalid Result constructor".into());
                        }
                        let key = match *variant {
                            try_from::OK_TAG => owned::OK_KEY,
                            try_from::ERR_TAG => owned::ERR_KEY,
                            _ => return Err("invalid Result variant".into()),
                        };
                        let ([operand], [value]) = (operands.as_slice(), values.as_slice()) else {
                            return Err("a Result variant has one payload".into());
                        };
                        let value = if operand.ty().unit() {
                            "undefined"
                        } else {
                            value
                        };
                        Ok(format!("{{ {key}: {value} }}"))
                    }
                    Aggregate::Adt(adt, Some(variant), None) if module.is_payload_enum(adt) => {
                        self.enum_value(adt, *variant, target, operands, &values)
                    }
                    Aggregate::Adt(adt, Some(variant), None) if module.is_result(adt) => {
                        self.enum_result(adt, *variant, target, operands, &values)
                    }
                    Aggregate::Adt(adt, Some(variant), None)
                        if module.is_option(adt)
                            && (module.bindings.owned_collections
                                && matches!(
                                    module.owned_type(target),
                                    Ok(owned::OwnedType::Option(_))
                                )
                                || !module.bindings.owned_collections
                                    && module.scalar_option(target)) =>
                    {
                        match (*variant, values.as_slice()) {
                            (NONE_TAG, []) => Ok(NONE_VALUE.into()),
                            (SOME_TAG, [value]) => Ok(format!("{SOME_PREFIX}{value}{SOME_SUFFIX}")),
                            _ => Err("unsupported Option variant".into()),
                        }
                    }
                    Aggregate::Adt(adt, Some(variant), None)
                        if values.is_empty()
                            && matches!(target, Type::Adt(target_adt) if target_adt.id == adt.id) =>
                    {
                        let variants = module.u32_variants(adt)?;
                        Ok(lookup(&variants, *variant, "enum variant")?.to_string())
                    }
                    Aggregate::Array(ty, _, _)
                        if ty.get().unsigned("U32")
                            || module.bindings.fixed_arrays
                                && (ty.get().unsigned("U8") || ty.get().fixed().is_some()) =>
                    {
                        Ok(format!("[{}]", values.join(", ")))
                    }
                    Aggregate::Adt(adt, None, None)
                        if module.range_kind(target) == Some(false)
                            && matches!(target, Type::Adt(t) if t == adt) =>
                    {
                        let [start, end] = values.as_slice() else {
                            return Err("a range has a start and an end".into());
                        };
                        Ok(format!("{{ start: {start}, end: {end} }}"))
                    }
                    Aggregate::Adt(adt, None, None) => {
                        if adt.builtin.as_deref() == Some("Tuple")
                            && values.is_empty()
                            && target.unit()
                        {
                            return Ok("undefined".into());
                        }
                        if module.bindings.fixed_arrays && Module::scalar_tuple(target)
                            || module
                                .tuple_arity(adt)
                                .is_ok_and(|arity| arity == values.len())
                        {
                            return Ok(format!("[{}]", values.join(", ")));
                        }
                        let fields = module.fields(adt)?;
                        if fields.len() != values.len() {
                            return Err("record field count mismatch".into());
                        }
                        let items = fields
                            .iter()
                            .zip(values)
                            .map(|(field, value)| format!("{field}: {value}"))
                            .collect::<Vec<_>>();
                        Ok(format!("{{ {} }}", items.join(", ")))
                    }
                    _ => Err("unsupported rvalue: Aggregate".into()),
                }
            }
            _ => Err("unsupported rvalue: UnaryOp".into()),
        }
    }

    /// `i32` arithmetic panics on overflow, division by zero and `MIN / -1`,
    /// as Rust does with overflow checks on. `f64` arithmetic and comparison
    /// are IEEE 754 in both languages, so they lower to the operators.
    fn signed_or_float(
        &mut self,
        op: &BinaryOp,
        left: &Operand,
        right: &Operand,
        target: &Type,
    ) -> Result<String> {
        let float = left.ty().f64();
        let a = self.operand(left)?;
        let b = self.operand(right)?;
        let compare = |operator: &str| Ok(format!("({a} {operator} {b})"));
        if matches!(
            op,
            BinaryOp::Lt | BinaryOp::Gt | BinaryOp::Le | BinaryOp::Ge
        ) {
            if !target.boolean() {
                return Err("comparisons must produce bool".into());
            }
            return match op {
                BinaryOp::Lt => compare("<"),
                BinaryOp::Gt => compare(">"),
                BinaryOp::Le => compare("<="),
                _ => compare(">="),
            };
        }
        if float {
            if !target.f64() {
                return Err("f64 arithmetic must produce f64".into());
            }
            let operator = match op {
                BinaryOp::Add(Overflow::Wrap) => "+",
                BinaryOp::Sub(Overflow::Wrap) => "-",
                BinaryOp::Mul(Overflow::Wrap) => "*",
                BinaryOp::Div(Overflow::Ub) => "/",
                BinaryOp::Rem(Overflow::Ub) => "%",
                _ => return Err("unsupported f64 operation".into()),
            };
            return compare(operator);
        }
        if !target.i32() {
            return Err("i32 arithmetic must produce i32".into());
        }
        self.emission.helpers.insert(Helper::I32Ops);
        Ok(match op {
            BinaryOp::Add(Overflow::Panic) => format!("$i32_checked({a} + {b})"),
            BinaryOp::Sub(Overflow::Panic) => format!("$i32_checked({a} - {b})"),
            BinaryOp::Mul(Overflow::Panic) => format!("$i32_checked({a} * {b})"),
            BinaryOp::Div(Overflow::Panic) => format!("$i32_div({a}, {b})"),
            BinaryOp::Rem(Overflow::Panic) => format!("$i32_rem({a}, {b})"),
            _ => return Err("unsupported i32 operation".into()),
        })
    }

    /// Bitwise operators and shifts on `u32` and `i32`. JavaScript's bitwise
    /// operators work on 32-bit two's complement, so `u32` results are
    /// reinterpreted with `>>> 0` and `i32` results are already exact (they
    /// are never `-0`). A shift amount must be below the bit width, or Rust
    /// panics with overflow checks on; `$shift` checks it before JavaScript
    /// would mask it to its low five bits.
    fn bitwise(
        &mut self,
        op: &BinaryOp,
        left: &Operand,
        right: &Operand,
        target: &Type,
    ) -> Result<String> {
        if self.module.bindings.checked_add_only {
            return Err("add-only runtime requested for a non-add scalar operation".into());
        }
        let unsigned = left.ty().unsigned("U32");
        if !(unsigned && target.unsigned("U32") || left.ty().i32() && target.i32()) {
            return Err("bitwise operations require u32 or i32 operands".into());
        }
        let a = self.operand(left)?;
        let b = self.operand(right)?;
        let shift = |helpers: &mut BTreeSet<Helper>, operator: &str| {
            helpers.insert(Helper::Shift);
            format!("({a} {operator} $shift({b}))")
        };
        let code = match op {
            BinaryOp::Shl(Overflow::Panic) | BinaryOp::Shr(Overflow::Panic) => {
                if !right.ty().unsigned("U32") && !right.ty().i32() {
                    return Err("shift amounts must be u32 or i32".into());
                }
                let operator = match (op, unsigned) {
                    (BinaryOp::Shl(_), _) => "<<",
                    (_, true) => ">>>",
                    (_, false) => ">>",
                };
                shift(&mut self.emission.helpers, operator)
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                if unsigned != right.ty().unsigned("U32") || !unsigned && !right.ty().i32() {
                    return Err("bitwise operands must have the same type".into());
                }
                let operator = match op {
                    BinaryOp::BitAnd => "&",
                    BinaryOp::BitOr => "|",
                    _ => "^",
                };
                format!("({a} {operator} {b})")
            }
            _ => return Err("unsupported shift".into()),
        };
        Ok(if unsigned && !matches!(op, BinaryOp::Shr(_)) {
            format!("({code} >>> 0)")
        } else {
            code
        })
    }

    fn host_contract(&self, ty: &Type) -> Result<String> {
        if ty.unit() {
            return Ok("unit".into());
        }
        if let Type::FnPtr(binder) = ty {
            return self.module.callback_contract(&binder.skip_binder);
        }
        if matches!(ty, Type::Ref(_, _, Mutability::Mut)) {
            return Err("mutable references cannot cross the checked host boundary".into());
        }
        self.module.owned_public_arg(ty)?.contract()
    }

    /// `for` loops over `a..b` and `a..=b`: `RangeInclusive::new`, the
    /// identity `IntoIterator::into_iter` on an iterator, and `next`.
    fn range_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        operands: &[Operand],
        args: &[String],
        destination: &Type,
    ) -> Option<String> {
        if !matches!(
            meta.name.first().and_then(PathPart::ident),
            Some("core" | "alloc")
        ) {
            return None;
        }
        let module = self.module;
        match (name, operands, args) {
            ("new", [start, end], [a, b])
                if meta.lang_item.as_deref() == Some("RangeInclusiveNew")
                    && module.range_kind(destination) == Some(true)
                    && (start.ty().word() && end.ty().word()
                        || start.ty().i32() && end.ty().i32()) =>
            {
                Some(format!("{{ start: {a}, end: {b}, exhausted: false }}"))
            }
            ("rev", [range], [value])
                if module.range_kind(range.ty()).is_some()
                    && matches!(
                        module.range_iter(destination),
                        Some(RangeIter::Rev | RangeIter::RevInclusive)
                    ) =>
            {
                Some(value.clone())
            }
            ("step_by", [range, step], [value, amount])
                if module.range_kind(range.ty()) == Some(false)
                    && step.ty().unsigned("Usize")
                    && module.range_iter(destination) == Some(RangeIter::StepBy) =>
            {
                self.emission.helpers.insert(Helper::StepBy);
                Some(format!("$step_by({value}, {amount})"))
            }
            // `array.iter()` is `array.as_slice().iter()`; `&array` and `&slice`
            // in a `for` loop call `IntoIterator::into_iter` on the borrow.
            ("as_slice", [array], [value])
                if matches!(array.ty(), Type::Ref(_, a, Mutability::Shared)
                    if matches!(a.get(), Type::Array(..)))
                    && matches!(destination, Type::Ref(_, s, Mutability::Shared)
                        if matches!(s.get(), Type::Slice(..))) =>
            {
                Some(value.clone())
            }
            // `Vec<T>` derefs to its JS array, so `v.iter()` and `for x in &v`
            // iterate it like a slice.
            ("deref", [items], [value])
                if module.scalar_vec_ref(items.ty())
                    && matches!(destination, Type::Ref(_, s, Mutability::Shared)
                        if matches!(s.get(), Type::Slice(..))) =>
            {
                Some(value.clone())
            }
            ("iter" | "into_iter", [items], [value])
                if module.range_iter(destination) == Some(RangeIter::Slice)
                    && (matches!(items.ty(), Type::Ref(_, a, Mutability::Shared)
                        if matches!(a.get(), Type::Array(..) | Type::Slice(..)))
                        || module.scalar_vec_ref(items.ty())) =>
            {
                Some(format!("{{ array: {value}, index: 0 }}"))
            }
            ("chars", [text], [value])
                if text.ty().borrowed_str()
                    && module.range_iter(destination) == Some(RangeIter::Chars) =>
            {
                Some(format!("{{ text: {value}, index: 0 }}"))
            }
            ("enumerate", [iter], [value])
                if module
                    .range_iter(iter.ty())
                    .and_then(RangeIter::inner)
                    .is_some()
                    && matches!(
                        module.range_iter(destination),
                        Some(RangeIter::Enumerate(_))
                    ) =>
            {
                Some(format!("{{ inner: {value}, count: 0 }}"))
            }
            ("into_iter", [range], [value])
                if module.range_iter(range.ty()).is_some()
                    && module.range_iter(range.ty()) == module.range_iter(destination)
                    && matches!((range.ty(), destination), (Type::Adt(a), Type::Adt(b)) if a.id == b.id) =>
            {
                Some(value.clone())
            }
            ("next", [receiver], [value])
                if (module.scalar_option(destination)
                    || module.bindings.fixed_arrays && module.fixed_iter_option(destination))
                    && matches!(receiver.ty(), Type::Ref(_, range, Mutability::Mut)
                        if module.range_iter(range.get()).is_some()) =>
            {
                let Type::Ref(_, range, _) = receiver.ty() else {
                    return None;
                };
                let kind = module.range_iter(range.get())?;
                let (helper, function) = kind.next();
                self.emission.helpers.insert(helper);
                if let RangeIter::Enumerate(inner) = kind {
                    // The inner iterator's `next` is passed in by name.
                    let (inner_helper, inner_next) = RangeIter::from(inner).next();
                    self.emission.helpers.insert(inner_helper);
                    return Some(format!("{function}({value}, {inner_next})"));
                }
                Some(format!("{function}({value})"))
            }
            _ => None,
        }
    }

    /// Recognise only Result<u32/i32, core::num::error::ParseIntError>.
    /// The opaque error stays private: only unwrap_or can discard it. This
    /// does not make ParseIntError a supported record or public result type.
    fn decimal_result(&self, ty: &Type) -> Option<bool> {
        let Type::Adt(adt) = ty else { return None };
        let [ok, err] = adt.generics.get("types")?.as_slice() else {
            return None;
        };
        let ok: Untagged<Type> = decode(ok).ok()?;
        let err: Untagged<Type> = decode(err).ok()?;
        let Type::Adt(error) = err.get() else {
            return None;
        };
        let meta = &self.module.records.get(&error.id)?.item_meta;
        if !self.module.is_result(adt)
            || meta.is_local
            || !matches!(meta.name.as_slice(), [root, num, module, item]
                if root.ident() == Some("core") && num.ident() == Some("num")
                    && module.ident() == Some("error") && item.ident() == Some("ParseIntError"))
        {
            return None;
        }
        (ok.get().unsigned("U32") || ok.get().i32()).then_some(ok.get().i32())
    }

    /// `unwrap`, `expect` and `unwrap_or` on `Option<u32>`/`Option<i32>` and
    /// on default-mode `Result<T, E>`. Rust's panic message is not observable
    /// here (every panic is `Error("Rust panic")`), so `expect` ignores it.
    fn unwrap_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        operands: &[Operand],
        args: &[String],
    ) -> Option<String> {
        let [root, owner, PathPart::Other(_), _] = meta.name.as_slice() else {
            return None;
        };
        if root.ident() != Some("core") {
            return None;
        }
        let receiver = operands.first()?.ty();
        // Scalar Options share one layout in both subsets.
        let option = owner.ident() == Some("option") && self.module.scalar_option(receiver);
        let result = !self.module.bindings.owned_collections
            && owner.ident() == Some("result")
            && matches!(receiver, Type::Adt(adt) if self.module.owned_result(adt)
                && matches!(self.module.result_sides(adt), Ok((result::Side::Unit | result::Side::Value(_), _))));
        let parsed = owner.ident() == Some("result")
            && name == "unwrap_or"
            && self.decimal_result(receiver).is_some();
        if !option && !result && !parsed {
            return None;
        }
        let (helper, function) = match (name, operands, option) {
            ("unwrap", [_], true) => (Helper::Unwrap, "$unwrap"),
            ("unwrap", [_], false) => (Helper::UnwrapOk, "$unwrap_ok"),
            ("expect", [_, message], true) if message.ty().borrowed_str() => {
                (Helper::Unwrap, "$unwrap")
            }
            ("expect", [_, message], false) if message.ty().borrowed_str() => {
                (Helper::UnwrapOk, "$unwrap_ok")
            }
            ("unwrap_or", [_, _], _) if parsed => (Helper::ParsedOr, "$parsed_or"),
            ("unwrap_or", [_, _], true) => (Helper::UnwrapOr, "$unwrap_or"),
            ("unwrap_or", [_, _], false) => (Helper::UnwrapOkOr, "$unwrap_ok_or"),
            _ => return None,
        };
        self.emission.helpers.insert(helper);
        let arguments = if name == "expect" { &args[..1] } else { args };
        Some(format!("{function}({})", arguments.join(", ")))
    }

    /// A tuple of owned values, such as the packed arguments of a closure
    /// taking a `String`. Private tuples are JS arrays.
    fn owned_tuple(&self, adt: &Adt) -> bool {
        self.module.bindings.owned_collections
            && adt.builtin.as_deref() == Some("Tuple")
            && adt.generics.get("types").is_some_and(|items| {
                !items.is_empty()
                    && items.iter().all(|item| {
                        decode::<Untagged<Type>>(item)
                            .is_ok_and(|item| self.module.owned_type(item.get()).is_ok())
                    })
            })
    }

    /// The function a closure argument runs: the `call_once` of the
    /// `FnOnce` impl Charon generates for the closure. It takes the closure
    /// state and its arguments packed as a tuple (a JS array).
    fn closure_body(&self, trait_ref: &Value) -> Result<String> {
        let refused = || "closure arguments must be local closures".to_owned();
        let target = &trait_ref["skip_binder"]["Untagged"]["kind"]["TraitImpl"];
        let id = target["id"].as_u64().ok_or_else(refused)?;
        if ["types", "const_generics", "trait_refs"].iter().any(|key| {
            target["generics"][*key]
                .as_array()
                .is_some_and(|args| !args.is_empty())
        }) {
            return Err(refused());
        }
        let implementation = self
            .module
            .trait_impls
            .iter()
            .find(|item| item["def_id"].as_u64() == Some(id))
            .ok_or_else(refused)?;
        let [method] = implementation["methods"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default()
        else {
            return Err(refused());
        };
        let function = method["skip_binder"]["id"]
            .as_u64()
            .and_then(|id| Id::try_from(id).ok())
            .ok_or_else(refused)?;
        let decl = lookup(&self.module.functions, function, "closure body")?;
        if !decl.item_meta.is_local || short_name(&decl.item_meta)? != "call_once" {
            return Err(refused());
        }
        self.module.function_name(decl)
    }

    /// `map`, `and_then`, `filter`, `is_some_and`, `is_none_or`, `map_or`,
    /// `unwrap_or_else` and `or_else` on an `Option` whose closure argument
    /// is a local closure. Options are `null | { value }`; operands are
    /// places, so reading one twice is safe.
    fn option_closure_call(
        &self,
        meta: &ItemMeta,
        name: &str,
        reference: &FunctionRef,
        call: &Call,
        args: &[String],
        destination: &Type,
    ) -> Result<Option<String>> {
        let [root, owner, PathPart::Other(_), _] = meta.name.as_slice() else {
            return Ok(None);
        };
        if root.ident() != Some("core") || owner.ident() != Some("option") {
            return Ok(None);
        }
        let Some(receiver) = call.args.first() else {
            return Ok(None);
        };
        let module = &self.module;
        let option = |ty: &Type| {
            module.scalar_option(ty)
                || module.bindings.owned_collections
                    && matches!(module.owned_type(ty), Ok(owned::OwnedType::Option(_)))
        };
        if !option(receiver.ty()) {
            return Ok(None);
        }
        let closure_ty = match (name, call.args.as_slice()) {
            (
                "map" | "and_then" | "filter" | "is_some_and" | "is_none_or" | "unwrap_or_else"
                | "or_else",
                [_, closure],
            )
            | ("map_or", [_, _, closure]) => closure.ty(),
            _ => return Ok(None),
        };
        if !matches!(closure_ty, Type::Adt(adt) if self.module.closure_state(adt)) {
            return Err(format!("{name:?} needs a closure literal argument"));
        }
        // The other bound is a builtin `Destruct`.
        let trait_refs: Vec<_> = reference
            .generics
            .get("trait_refs")
            .into_iter()
            .flatten()
            .filter(|bound| {
                bound["skip_binder"]["Untagged"]["kind"]
                    .get("BuiltinOrAuto")
                    .is_none()
            })
            .collect();
        let [trait_ref] = trait_refs.as_slice() else {
            return Err(format!("{name:?}: expected one closure bound"));
        };
        let body = self.closure_body(trait_ref)?;
        let o = &args[0];
        let state = args.last().expect("closure argument");
        let some = |value: &str| format!("{body}({state}, [{value}])");
        let code = match name {
            "map" if option(destination) => {
                format!(
                    "({o} === null ? null : {{ value: {} }})",
                    some(&format!("{o}.value"))
                )
            }
            "and_then" if option(destination) => {
                format!("({o} === null ? null : {})", some(&format!("{o}.value")))
            }
            "filter" => format!(
                "({o} !== null && {} ? {o} : null)",
                some(&format!("{o}.value"))
            ),
            "is_some_and" => format!("({o} !== null && {})", some(&format!("{o}.value"))),
            "is_none_or" => format!("({o} === null || {})", some(&format!("{o}.value"))),
            "map_or" => format!(
                "({o} === null ? {} : {})",
                args[1],
                some(&format!("{o}.value"))
            ),
            "unwrap_or_else" => format!("({o} === null ? {body}({state}, []) : {o}.value)"),
            "or_else" if option(destination) => {
                format!("({o} === null ? {body}({state}, []) : {o})")
            }
            _ => return Err(format!("unsupported Option closure result for {name:?}")),
        };
        Ok(Some(code))
    }

    /// For a `&mut String` borrow `temp` of a local: the borrow a later call of
    /// this block takes, when `temp` reaches it through reborrows and moves
    /// alone, each used once, with no branch or loop between.
    fn cell_copy_call(&self, temp: Id, rest: &[Statement]) -> Option<Id> {
        if self.place_uses.get(&temp) != Some(&2) {
            return None;
        }
        let mut chain = vec![temp];
        for statement in rest {
            match &statement.kind {
                StatementKind::Assign(dest, Rvalue::Ref(borrow))
                    if let PlaceKind::Local(next) = dest.kind
                        && let PlaceKind::Projection(base, Projection::Deref) =
                            &borrow.place.kind
                        && let PlaceKind::Local(from) = base.kind
                        && chain.contains(&from) =>
                {
                    if self.place_uses.get(&next) != Some(&2) {
                        return None;
                    }
                    chain.push(next);
                }
                StatementKind::Assign(dest, Rvalue::Use(Operand::Move(from), _))
                    if let PlaceKind::Local(next) = dest.kind
                        && matches!(from.kind, PlaceKind::Local(id) if chain.contains(&id)) =>
                {
                    if self.place_uses.get(&next) != Some(&2) {
                        return None;
                    }
                    chain.push(next);
                }
                // Calls that take no borrow of the chain cannot reach the lent
                // local, which Rust forbids touching while it is borrowed.
                StatementKind::Call(call) => {
                    let last = *chain.last()?;
                    let taken: Vec<Id> = call
                        .call
                        .args
                        .iter()
                        .filter_map(|arg| match arg {
                            Operand::Move(place) | Operand::Copy(place, _) => match place.kind {
                                PlaceKind::Local(id) if chain.contains(&id) => Some(id),
                                _ => None,
                            },
                            _ => None,
                        })
                        .collect();
                    match taken.as_slice() {
                        [] => {}
                        [id] if *id == last => return Some(last),
                        _ => return None,
                    }
                }
                StatementKind::Assign(..) => {}
                kind if ignored(kind) => {}
                _ => return None,
            }
        }
        None
    }

    /// The copies back into lent locals after a call (`cell_copy_call`).
    fn call_copy_backs(&mut self, call: &Call) -> Vec<(String, String)> {
        call.args
            .iter()
            .filter_map(|arg| match arg {
                Operand::Move(place) => match place.kind {
                    PlaceKind::Local(id) => self.cell_copies.remove(&id),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    // The accessor closes over the caller's place, not its current string.
    fn text_cell(read: &str, write: &str) -> String {
        format!(
            "{{ get value() {{ return {read}; }}, set value($textValue) {{ {write} = $textValue; }} }}"
        )
    }

    /// `push_str`, `+= &str` and `clear` on a `&mut String` temporary.
    fn text_mut_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        call: &Call,
    ) -> Result<Option<String>> {
        Ok(self
            .text_mut_parts(meta, name, call)?
            .map(|(target, value, _)| format!("({target} = {value}, undefined)")))
    }

    /// A `push_str`, `+=`, `push` or `clear` through a `&mut String` cell
    /// parameter, as the write statement `cell.value = text` (the call's
    /// result is `undefined`).
    fn cell_text_write(&mut self, call: &Call) -> Result<Option<String>> {
        let llbc::Function::Regular(reference) = &call.func;
        let FunctionKind::Fun(id) = reference.kind;
        let decl = lookup(&self.module.functions, id, "callee")?;
        let meta = &decl.item_meta;
        if meta.is_local {
            return Ok(None);
        }
        let name = short_name(meta)?;
        Ok(match self.text_mut_parts(meta, name, call)? {
            Some((target, value, true)) => Some(format!("{target} = {value}")),
            _ => None,
        })
    }

    /// The written place, the new text, and whether the place is a cell parameter.
    fn text_mut_parts(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        call: &Call,
    ) -> Result<Option<(String, String, bool)>> {
        let Some(Operand::Move(Place {
            kind: PlaceKind::Local(temp),
            ..
        })) = call.args.first()
        else {
            return Ok(None);
        };
        let (current, target, cell) = if let Some((current, target)) = self.text_targets.get(temp) {
            (current.clone(), target.clone(), false)
        } else if self.module.mut_string(call.args[0].ty()) {
            let value = format!("{}.value", self.local(*temp));
            (value.clone(), value, true)
        } else {
            return Ok(None);
        };
        let [root, owner, PathPart::Other(_), _] = meta.name.as_slice() else {
            return Err("a `&mut String` can only receive push, push_str, += or clear".into());
        };
        if root.ident() != Some("alloc") || owner.ident() != Some("string") {
            return Err("a `&mut String` can only receive push, push_str, += or clear".into());
        }
        let value = match (name, &call.args[1..]) {
            ("push_str" | "add_assign", [text]) if text.ty().borrowed_str() => {
                format!("{current} + {}", self.operand(text)?)
            }
            ("clear", []) => "\"\"".into(),
            ("push", [c]) if c.ty().char_() => {
                let code = self.operand(c)?;
                // A cell write spells a literal character as a string literal.
                match code.parse::<u32>().ok().and_then(char::from_u32) {
                    Some(literal) if cell => {
                        format!("{current} + {}", js_string(&literal.to_string()))
                    }
                    _ => format!("{current} + String.fromCodePoint({code})"),
                }
            }
            _ => return Err("a `&mut String` can only receive push, push_str, += or clear".into()),
        };
        Ok(Some((target, value, cell)))
    }

    fn call(&mut self, call: &Call, destination: &Type) -> Result<String> {
        let llbc::Function::Regular(reference) = &call.func;
        let FunctionKind::Fun(id) = reference.kind;
        let decl = lookup(&self.module.functions, id, "callee")?;
        let meta = &decl.item_meta;
        let name = short_name(meta)?;
        if !meta.is_local
            && self.module.is_string(destination)
            && matches!(meta.name.as_slice(), [root, owner, _] if root.ident() == Some("core") && owner.ident() == Some("hint"))
            && name == "must_use"
            && let [input] = call.args.as_slice()
            && self.module.is_string(input.ty())
        {
            return self.operand(input);
        }
        if !meta.is_local
            && let Some(code) = self.text_mut_call(meta, name, call)?
        {
            return Ok(code);
        }
        if !meta.is_local
            && matches!(meta.name.as_slice(), [root, owner, PathPart::Other(_), _]
                if root.ident() == Some("alloc") && owner.ident() == Some("slice"))
            && matches!(name, "sort_by" | "sort_by_key" | "sort_by_cached_key")
        {
            return Err("custom slice sort comparators and keys are unsupported".into());
        }
        let args = self.operands(&call.args)?;
        let joined = args.join(", ");
        if meta.is_local && meta.is_extern {
            let signature: Signature = decode(&decl.signature)?;
            let Body::Extern(external) = decode(&decl.body)? else {
                return Err("expected an unlinked foreign function".into());
            };
            let contracts = &self.module.bindings.host_signatures;
            if signature.is_variadic {
                return Err(format!("variadic host signature for {name:?}"));
            }
            if contracts.is_empty() {
                if !signature.output.get().host_type()
                    || !signature.inputs.iter().all(|ty| ty.get().host_type())
                {
                    return Err(format!("unsupported host signature for {name:?}"));
                }
            } else {
                let expected = contracts
                    .get(&external.symbol)
                    .ok_or_else(|| format!("missing checked host signature for {name:?}"))?;
                let params = signature
                    .inputs
                    .iter()
                    .map(|ty| self.host_contract(ty.get()))
                    .collect::<Result<Vec<_>>>()?;
                let result = self.host_contract(signature.output.get())?;
                if expected != &(params, result) {
                    return Err(format!(
                        "host signature disagrees with checked bindings for {name:?}"
                    ));
                }
            }
            let (module, imported) = self
                .module
                .bindings
                .imports
                .get(&external.symbol)
                .filter(|_| external.definition == "Unlinked")
                .ok_or_else(|| format!("missing host import for {:?}", external.symbol))?;
            if !contracts.is_empty() && imported != &external.symbol {
                return Err(format!(
                    "checked host import must preserve its symbol for {name:?}"
                ));
            }
            let alias = self.emission.import_host(
                decl.def_id,
                self.module.bindings.stable_host_imports,
                &external.symbol,
                module,
                imported,
            )?;
            return Ok(format!("{alias}({joined})"));
        }
        if self.module.emits_function(decl) {
            if ["types", "const_generics", "trait_refs"].iter().any(|key| {
                reference
                    .generics
                    .get(*key)
                    .is_some_and(|args| !args.is_empty())
            }) {
                return Err("generic call".into());
            }
            return Ok(format!("{}({joined})", self.module.function_name(decl)?));
        }
        if self.module.bindings.fixed_arrays
            && !meta.is_local
            && let Some(code) = self.array_call(meta, name, &call.args, &args, destination)
        {
            return Ok(code);
        }
        if self.module.bindings.dependency_root.is_some()
            && !matches!(
                meta.name.first().and_then(PathPart::ident),
                Some("core" | "alloc")
            )
        {
            return Err(format!("missing dependency body for {name:?}"));
        }
        if name == "parse"
            && matches!(meta.name.as_slice(), [root, owner, PathPart::Other(_), _]
                if root.ident() == Some("core") && owner.ident() == Some("str"))
            && let [text] = call.args.as_slice()
            && text.ty().borrowed_str()
            && let Type::Adt(result) = destination
            && reference.generics.get("types") == result.generics.get("types")
            && let Some(signed) = self.decimal_result(destination)
        {
            self.emission.helpers.insert(Helper::ParseDecimal);
            self.emission.split_text = true;
            return Ok(format!("$parse_decimal({joined}, {signed})"));
        }
        if let Some((code, helper)) = scalar_method(meta, name, &call.args, &args, destination)? {
            if self.module.bindings.checked_add_only {
                return Err("add-only runtime requested for a non-add scalar operation".into());
            }
            if helper.is_some() && !self.module.scalar_option(destination) {
                return Err("checked arithmetic must produce Option<u32> or Option<i32>".into());
            }
            self.emission.helpers.extend(helper);
            return Ok(code);
        }
        if self.module.bindings.owned_collections
            && let Some(code) = self.owned_call(meta, name, &call.args, &args, destination)?
        {
            return Ok(code);
        }
        // `==` / `!=` on `&str` and `String` compare contents: equal UTF-8 is
        // equal UTF-16 for well-formed text.
        if self.module.bindings.owned_collections
            && matches!(meta.name.first().and_then(PathPart::ident), Some("core" | "alloc"))
            && matches!(name, "eq" | "ne")
            && destination.boolean()
            && let [left, right] = call.args.as_slice()
            && [left, right].into_iter().all(|operand| {
                matches!(operand.ty(), Type::Ref(_, text, Mutability::Shared)
                    if text.get().borrowed_str() || self.module.owned_type(text.get()) == Ok(owned::OwnedType::Text))
            })
        {
            let operator = if name == "eq" { STRICT_EQ } else { STRICT_NE };
            return Ok(format!("({} {operator} {})", args[0], args[1]));
        }
        if let Some(code) =
            self.option_closure_call(meta, name, reference, call, &args, destination)?
        {
            return Ok(code);
        }
        if let Some(code) = self.unwrap_call(meta, name, &call.args, &args) {
            return Ok(code);
        }
        if let Some(code) = self.try_call(meta, name, call, &args, destination)? {
            return Ok(code);
        }
        match (meta.name.as_slice(), name, call.args.as_slice()) {
            ([root, slice, PathPart::Other(_), _], "len", [receiver])
                if root.ident() == Some("core")
                    && slice.ident() == Some("slice")
                    && (receiver.ty().borrowed_bytes()
                        || Module::scalar_slice_ref(receiver.ty()))
                    && destination.unsigned("Usize") =>
            {
                return Ok(format!("{}.length", args[0]));
            }
            ([root, slice, index, PathPart::Other(_), _], "index", [offset, receiver])
                if root.ident() == Some("core")
                    && slice.ident() == Some("slice")
                    && index.ident() == Some("index")
                    && offset.ty().unsigned("Usize")
                    && (receiver.ty().borrowed_bytes()
                        && matches!(destination, Type::Ref(_, value, Mutability::Shared) if value.get().unsigned("U8"))
                        || matches!((receiver.ty(), destination),
                            (Type::Ref(_, slice, Mutability::Shared), Type::Ref(_, value, Mutability::Shared))
                            if matches!(slice.get(), Type::Slice(item, _)
                                if scalar_name(item.get()).is_some()
                                    && scalar_name(item.get()) == scalar_name(value.get())))) =>
            {
                self.emission.helpers.insert(Helper::Index);
                return Ok(format!("$index({}, {})", args[1], args[0]));
            }
            _ => {}
        }
        if let Some(code) = self.range_call(meta, name, &call.args, &args, destination) {
            return Ok(code);
        }
        if let [root, owner, PathPart::Other(_), _] = meta.name.as_slice()
            && root.ident() == Some("core")
        {
            match (owner.ident(), name, call.args.as_slice()) {
                (Some("fmt"), "from_str", [_]) => {
                    // Literal formatting arguments only feed the supported panic_fmt path.
                    return Ok(args[0].clone());
                }
                (Some("array"), "index", [receiver, index]) => {
                    if let Type::Ref(_, array, Mutability::Shared) = receiver.ty()
                        && let Type::Array(element, _, _) = array.get()
                        && element.get().unsigned("U32")
                        && index.ty().unsigned("Usize")
                        && matches!(destination, Type::Ref(_, value, Mutability::Shared)
                            if value.get().unsigned("U32"))
                    {
                        self.emission.helpers.insert(Helper::Index);
                        return Ok(format!("$index({joined})"));
                    }
                }
                _ => {}
            }
        }
        Err(format!("foreign Rust call {name:?}"))
    }

    fn switch(&mut self, switch: &Switch, depth: usize, lines: &mut Vec<String>) -> Result<()> {
        let condition = match &switch.data.scrutinee {
            Scrutinee::Value(condition) => condition,
            Scrutinee::Discriminant(place) => {
                let Type::Adt(adt) = place.ty.get() else {
                    return Err("expected an enum place".into());
                };
                if self.module.is_option(adt) {
                    return self.option_switch(switch, depth, lines);
                }
                if self.module.owned_result(adt) {
                    return self.owned_result_switch(switch, place, adt, depth, lines);
                }
                if self.module.try_flow(adt) {
                    return self.flow_switch(switch, place, adt, depth, lines);
                }
                if self.module.is_result(adt) {
                    return self.result_switch(switch, place, adt, depth, lines);
                }
                if self.module.is_payload_enum(adt) {
                    return self.payload_enum_switch(switch, place, adt, depth, lines);
                }
                return self.enum_switch(switch, place, adt, depth, lines);
            }
        };
        let fallback = switch.data.fallback.ok_or("missing value switch default")?;
        let indent = "  ".repeat(depth);
        if condition.ty().boolean() {
            let [(label, branch)] = switch.data.branches.as_slice() else {
                return Err("expected one Boolean false label".into());
            };
            let when_false = switch
                .branches
                .get(*branch)
                .ok_or("missing Boolean false branch")?;
            let when_true = switch
                .branches
                .get(fallback)
                .ok_or("missing Boolean true branch")?;
            if switch.branches.len() != 2
                || *branch == fallback
                || !label.get().ty.get().boolean()
                || !matches!(label.get().kind, ConstantKind::Bool(false))
            {
                return Err("expected a Boolean false branch and a true fallback".into());
            }
            let condition = self.operand(condition)?;
            if self.module.bindings.readable_locals {
                let when_true_empty = when_true.statements.iter().all(|stmt| ignored(&stmt.kind));
                let when_false_empty = when_false.statements.iter().all(|stmt| ignored(&stmt.kind));
                if when_true_empty || when_false_empty {
                    let (test, branch) = if when_true_empty {
                        (format!("!({condition})"), when_false)
                    } else {
                        (condition, when_true)
                    };
                    lines.push(format!("{indent}if ({test}) {{"));
                    self.block(branch, depth + 1, lines)?;
                    lines.push(format!("{indent}}}"));
                    return Ok(());
                }
            }
            lines.push(format!("{indent}if ({condition}) {{"));
            self.block(when_true, depth + 1, lines)?;
            lines.push(format!("{indent}}} else {{"));
            self.block(when_false, depth + 1, lines)?;
            lines.push(format!("{indent}}}"));
            return Ok(());
        }
        let width = if condition.ty().unsigned("U32") {
            "U32"
        } else if condition.ty().unsigned("U8") {
            "U8"
        } else if condition.ty().i32() {
            "I32"
        } else {
            return Err("only bool, u8, u32 and i32 switches are supported".into());
        };

        let mut labels = vec![Vec::new(); switch.branches.len()];
        let mut seen = BTreeSet::new();
        for (label, branch) in &switch.data.branches {
            let label = label.get();
            let matches_width = if width == "I32" {
                label.ty.get().i32()
                    && matches!(&label.kind, ConstantKind::Integer(IntegerConstant::Signed(kind, _)) if kind == width)
            } else {
                label.ty.get().unsigned(width)
                    && matches!(&label.kind, ConstantKind::Integer(IntegerConstant::Unsigned(kind, _)) if kind == width)
            };
            if !matches_width {
                return Err("integer switch labels must match the scrutinee width".into());
            }
            let label = constant(label)?;
            if !seen.insert(label.clone()) {
                return Err("duplicate integer switch label".into());
            }
            labels
                .get_mut(*branch)
                .ok_or("missing integer switch branch")?
                .push(format!("case {label}:"));
        }
        labels
            .get_mut(fallback)
            .ok_or("missing integer switch default")?
            .push("default:".into());
        if labels.iter().any(Vec::is_empty) {
            return Err("unreferenced integer switch branch".into());
        }

        self.switch_arms(
            &self.operand(condition)?,
            labels.into_iter().zip(&switch.branches),
            depth,
            lines,
        )
    }

    fn switch_arms<'b>(
        &mut self,
        selector: &str,
        arms: impl IntoIterator<Item = (Vec<String>, &'b Block)>,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let indent = "  ".repeat(depth);
        lines.push(format!("{indent}switch ({selector}) {{"));
        for (labels, arm) in arms {
            let (last, preceding) = labels.split_last().ok_or("missing switch labels")?;
            for label in preceding {
                lines.push(format!("{indent}  {label}"));
            }
            lines.push(format!("{indent}  {last} {{"));
            self.block(arm, depth + 2, lines)?;
            let ends_with_jump = arm
                .statements
                .iter()
                .rev()
                .find(|stmt| !ignored(&stmt.kind))
                .is_some_and(|stmt| {
                    matches!(
                        stmt.kind,
                        StatementKind::Return
                            | StatementKind::Panic(_)
                            | StatementKind::Break(_)
                            | StatementKind::Continue(_)
                    )
                });
            if !ends_with_jump {
                lines.push(format!("{indent}    break;"));
            }
            lines.push(format!("{indent}  }}"));
        }
        lines.push(format!("{indent}}}"));
        Ok(())
    }

    fn option_switch(
        &mut self,
        switch: &Switch,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let Scrutinee::Discriminant(place) = &switch.data.scrutinee else {
            return Err("expected an Option discriminant".into());
        };
        let Type::Adt(adt) = place.ty.get() else {
            return Err("expected an Option place".into());
        };
        if !(self.module.bindings.owned_collections || self.module.scalar_option(place.ty.get()))
            || !self.module.is_option(adt)
        {
            return Err("only exhaustive Option matches are supported".into());
        }
        let mut none = None;
        let mut some = None;
        for (label, index) in &switch.data.branches {
            let ConstantKind::Discriminant(kind, variant) = &label.get().kind else {
                return Err("expected an Option variant label".into());
            };
            let slot = match *variant {
                NONE_TAG => &mut none,
                SOME_TAG => &mut some,
                _ => return Err("invalid Option variant label".into()),
            };
            if kind.id != adt.id || slot.replace(*index).is_some() {
                return Err("invalid Option variant label".into());
            }
        }
        // `if let`, `_` arms and guards leave one variant to the fallback arm.
        let (Some(none), Some(some)) =
            (none.or(switch.data.fallback), some.or(switch.data.fallback))
        else {
            return Err("missing Option variant".into());
        };
        if none == some {
            return Err("Option variants must select distinct arms".into());
        }
        let none = switch.branches.get(none).ok_or("missing None arm")?;
        let some = switch.branches.get(some).ok_or("missing Some arm")?;
        let selector = self.place(place, false)?;
        let indent = "  ".repeat(depth);
        lines.push(format!("{indent}if ({selector} === {NONE_VALUE}) {{"));
        self.block(none, depth + 1, lines)?;
        lines.push(format!("{indent}}} else {{"));
        self.block(some, depth + 1, lines)?;
        lines.push(format!("{indent}}}"));
        Ok(())
    }

    // Forward an expression into the very next statement only. The
    // intervening reads must be plain lexical values so the first effect
    // is still the original expression. Standard library lowering can
    // look up a JS receiver property before evaluating its arguments.
    fn next_uses_expression(&self, statement: &Statement, temporary: Id) -> bool {
        let operands = match &statement.kind {
            StatementKind::Assign(dest, rvalue) if matches!(dest.kind, PlaceKind::Local(_)) => {
                match rvalue {
                    Rvalue::Use(operand, _) | Rvalue::UnaryOp(_, operand) => {
                        std::slice::from_ref(operand)
                    }
                    Rvalue::BinaryOp(_, left, right) => {
                        return self.early_read([left, right], temporary);
                    }
                    Rvalue::Aggregate(_, operands) => operands.as_slice(),
                    Rvalue::Ref(borrow) => return borrowed_local(&borrow.place) == Some(temporary),
                    Rvalue::Discriminant(place) => {
                        return matches!(place.kind, PlaceKind::Local(id) if id == temporary);
                    }
                }
            }
            StatementKind::Call(call) if matches!(call.dest.kind, PlaceKind::Local(_)) => {
                let llbc::Function::Regular(reference) = &call.call.func;
                let FunctionKind::Fun(id) = reference.kind;
                if !self.module.functions.get(&id).is_some_and(|decl| {
                    decl.item_meta.is_local
                        || (self.module.bindings.owned_collections
                            && owned::vec_push(&decl.item_meta))
                }) {
                    return false;
                }
                call.call.args.as_slice()
            }
            _ => return false,
        };
        self.early_read(operands, temporary)
    }

    fn early_read<'b>(
        &self,
        operands: impl IntoIterator<Item = &'b Operand>,
        temporary: Id,
    ) -> bool {
        for operand in operands {
            if operand_reads(operand, temporary) {
                return true;
            }
            match operand {
                Operand::Const(_) => {}
                Operand::Copy(place, _) | Operand::Move(place) if matches!(place.kind, PlaceKind::Local(id) if !self.expressions.contains_key(&id)) =>
                    {}
                _ => return false,
            }
        }
        false
    }

    // Forward a result into an immediately following local assignment or
    // return. The expression still runs at the original statement's position.
    fn assignment(
        &mut self,
        dest: &Place,
        rhs: &str,
        rest: &[Statement],
        indent: &str,
        lines: &mut Vec<String>,
    ) -> Result<usize> {
        if self.module.bindings.fixed_arrays
            && let PlaceKind::Projection(base, Projection::Deref) = &dest.kind
            && matches!(base.ty.get(), Type::Ref(_, inner, Mutability::Mut) if inner.get().fixed().is_some())
        {
            self.emission.helpers.insert(Helper::Overwrite);
            lines.push(format!(
                "{indent}$overwrite({}, {rhs});",
                self.place(base, false)?
            ));
            return Ok(0);
        }
        if self.module.bindings.compact_locals
            && dest.ty.get().unit()
            && let PlaceKind::Local(temp) = dest.kind
            && self.uses.get(&temp) == Some(&1)
        {
            self.discarded.insert(temp);
            if rhs != "undefined" {
                lines.push(format!("{indent}{rhs};"));
            }
            return Ok(0);
        }
        if self.module.bindings.readable_locals
            && let PlaceKind::Local(temp) = dest.kind
            && !self.names.contains_key(&temp)
            && let Some((index, next)) = rest
                .iter()
                .enumerate()
                .find(|(_, next)| !ignored(&next.kind))
        {
            if self.module.bindings.compact_locals
                && temp != 0
                && self.uses.get(&temp) == Some(&2)
                && self.next_uses_expression(next, temp)
            {
                self.expressions.insert(temp, format!("({rhs})"));
                self.discarded.insert(temp);
                return Ok(0);
            }
            let code = match &next.kind {
                StatementKind::Assign(slot, Rvalue::Use(operand, _))
                    if temp != 0
                        && self.uses.get(&temp) == Some(&2)
                        && matches!(slot.kind, PlaceKind::Local(id) if id != temp)
                        && operand_reads(operand, temp) =>
                {
                    self.operand(operand)?;
                    self.discarded.insert(temp);
                    Some(format!("{} = {rhs};", self.place(slot, true)?))
                }
                StatementKind::Return if temp == 0 => Some(format!("return {rhs};")),
                _ => None,
            };
            if let Some(code) = code {
                lines.push(format!("{indent}{code}"));
                return Ok(index + 1);
            }
        }
        lines.push(format!("{indent}{} = {rhs};", self.place(dest, true)?));
        Ok(0)
    }

    // Only local/constant operands: no property reads, indexing or host effects.
    fn plain_operand(operand: &Operand) -> bool {
        matches!(operand, Operand::Const(_))
            || matches!(operand, Operand::Copy(place, _) | Operand::Move(place)
                if matches!(place.kind, PlaceKind::Local(_)))
    }

    fn comparison(value: &Rvalue) -> bool {
        matches!(value, Rvalue::BinaryOp(BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Gt, a, b)
            if Self::plain_operand(a) && Self::plain_operand(b))
    }

    // Every removed definition must feed the recovered condition. A temporary
    // may have just one use overall and still be read later in the loop body.
    fn guard_dependencies(condition: Id, prefix: &[(Id, &Statement)]) -> bool {
        let mut needed = BTreeSet::from([condition]);
        for (temp, statement) in prefix.iter().rev() {
            if !needed.remove(temp) {
                return false;
            }
            let mut add_operand = |operand: &Operand| {
                if let Operand::Copy(place, _) | Operand::Move(place) = operand
                    && let PlaceKind::Local(id) = place.kind
                {
                    needed.insert(id);
                }
            };
            match &statement.kind {
                StatementKind::Assign(_, Rvalue::Use(operand, _) | Rvalue::UnaryOp(_, operand)) => {
                    add_operand(operand);
                }
                StatementKind::Assign(_, Rvalue::BinaryOp(_, left, right)) => {
                    add_operand(left);
                    add_operand(right);
                }
                StatementKind::Assign(_, Rvalue::Ref(borrow)) => {
                    let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind else {
                        return false;
                    };
                    let PlaceKind::Local(id) = base.kind else {
                        return false;
                    };
                    needed.insert(id);
                }
                StatementKind::Call(call) => call.call.args.iter().for_each(add_operand),
                _ => return false,
            }
        }
        prefix.iter().all(|(id, _)| !needed.contains(id))
    }

    // The entire prefix must be single-use unnamed temporaries, built only from
    // local reads, widening casts, shared-byte reborrows, slice length and scalar
    // comparisons. No checked arithmetic, indexing, user call, write to a source,
    // or branch can move across the test. Stable typed-array length is part of
    // the public slice contract. Continue still targets the test, once per turn.
    fn loop_guard(&mut self, body: &Block) -> Result<Option<byte_loop::LoopGuard>> {
        let mut prefix: Vec<(Id, &Statement)> = Vec::new();
        for (index, statement) in body.statements.iter().enumerate() {
            if ignored(&statement.kind) {
                continue;
            }
            if let StatementKind::Switch(switch) = &statement.kind {
                let (Scrutinee::Value(condition), Some(fallback)) =
                    (&switch.data.scrutinee, switch.data.fallback)
                else {
                    return Ok(None);
                };
                let [(label, branch)] = switch.data.branches.as_slice() else {
                    return Ok(None);
                };
                if !condition.ty().boolean()
                    || switch.branches.len() != 2
                    || *branch == fallback
                    || !label.get().ty.get().boolean()
                    || !matches!(label.get().kind, ConstantKind::Bool(false))
                {
                    return Ok(None);
                }
                let Some(when_false) = switch.branches.get(*branch) else {
                    return Ok(None);
                };
                let Some(when_true) = switch.branches.get(fallback) else {
                    return Ok(None);
                };
                let false_actions: Vec<_> = when_false
                    .statements
                    .iter()
                    .filter(|s| !ignored(&s.kind))
                    .collect();
                if !matches!(false_actions.as_slice(), [s] if matches!(s.kind, StatementKind::Break(0)))
                    || !when_true.statements.iter().all(|s| ignored(&s.kind))
                    || !matches!(condition, Operand::Copy(p, _) | Operand::Move(p)
                        if matches!(p.kind, PlaceKind::Local(id) if prefix.last().is_some_and(|(temp, s)| *temp == id
                            && matches!(&s.kind, StatementKind::Assign(_, value) if Self::comparison(value)))))
                {
                    return Ok(None);
                }
                let Some(&(condition_id, _)) = prefix.last() else {
                    return Ok(None);
                };
                if !Self::guard_dependencies(condition_id, &prefix) {
                    return Ok(None);
                }
                // Commit only after the complete structural match. Render each
                // validated expression through the normal type-checking printer.
                for (temp, statement) in &prefix {
                    let rhs = match &statement.kind {
                        StatementKind::Assign(dest, value) => self.value(value, dest.ty.get())?,
                        StatementKind::Call(call) => self.call(&call.call, call.dest.ty.get())?,
                        _ => unreachable!(),
                    };
                    self.expressions.insert(*temp, rhs);
                }
                let test = self.operand(condition)?;
                for (temp, _) in &prefix {
                    self.expressions.remove(temp);
                    self.discarded.insert(*temp);
                }
                return Ok(Some(byte_loop::LoopGuard {
                    test,
                    start: index + 1,
                    byte_bound: self
                        .module
                        .bindings
                        .compact_locals
                        .then(|| byte_loop::byte_bound(&prefix))
                        .flatten(),
                }));
            }
            if prefix.last().is_some_and(|(_, s)| {
                matches!(&s.kind,
                StatementKind::Assign(_, value) if Self::comparison(value))
            }) {
                return Ok(None);
            }
            let dest = match &statement.kind {
                StatementKind::Assign(dest, value) => {
                    let safe = match value {
                        Rvalue::Use(op, _) | Rvalue::UnaryOp(UnaryOp::Cast(_), op) => {
                            Self::plain_operand(op)
                        }
                        Rvalue::Ref(borrow) if dest.ty.get().borrowed_bytes() => {
                            matches!(&borrow.place.kind, PlaceKind::Projection(base, Projection::Deref)
                                if matches!(base.kind, PlaceKind::Local(_)) && base.ty.get().borrowed_bytes())
                        }
                        _ => Self::comparison(value),
                    };
                    if !safe {
                        return Ok(None);
                    }
                    dest
                }
                StatementKind::Call(call) => {
                    let llbc::Function::Regular(reference) = &call.call.func;
                    let FunctionKind::Fun(id) = reference.kind;
                    let callee = lookup(&self.module.functions, id, "callee")?;
                    if callee.item_meta.is_local
                        || !matches!((callee.item_meta.name.as_slice(), call.call.args.as_slice()),
                            ([root, slice, PathPart::Other(_), name], [receiver])
                            if root.ident() == Some("core") && slice.ident() == Some("slice")
                                && name.ident() == Some("len") && receiver.ty().borrowed_bytes()
                                && Self::plain_operand(receiver) && call.dest.ty.get().unsigned("Usize"))
                        || call.on_unwind.statements.iter().any(|s| {
                            !matches!(
                                s.kind,
                                StatementKind::StorageDead(_)
                                    | StatementKind::UnwindResume
                                    | StatementKind::UndefinedBehavior
                            )
                        })
                    {
                        return Ok(None);
                    }
                    &call.dest
                }
                _ => return Ok(None),
            };
            let PlaceKind::Local(temp) = dest.kind else {
                return Ok(None);
            };
            if temp == 0 || self.names.contains_key(&temp) || self.uses.get(&temp) != Some(&2) {
                return Ok(None);
            }
            prefix.push((temp, statement));
        }
        Ok(None)
    }

    fn block(&mut self, block: &Block, depth: usize, lines: &mut Vec<String>) -> Result<()> {
        self.statements(&block.statements, depth, lines)
    }

    fn statements(
        &mut self,
        statements: &[Statement],
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let indent = "  ".repeat(depth);
        let mut resume = 0;
        for (position, statement) in statements.iter().enumerate() {
            if position < resume {
                continue;
            }
            let rest = &statements[position + 1..];
            match &statement.kind {
                // Shared-only LLBC node. Keep the differential reference's
                // historical refusal rather than lowering it here.
                StatementKind::Assert(_) => return Err("unsupported assertion".into()),
                StatementKind::StorageLive(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Borrowck(Borrowck::FakeRead(_)) => {}
                StatementKind::Drop { place, .. }
                    if self.module.bindings.owned_collections
                        && self.module.owned_type(place.ty.get()).is_ok() => {}
                // A closure's state has no destructor in JS.
                StatementKind::Drop { place, .. }
                    if self.module.dropless_closure(place.ty.get()) => {}
                // `&mut text` names the place that `text_mut_call` reassigns.
                StatementKind::Assign(dest, Rvalue::Ref(borrow))
                    if self.module.bindings.owned_collections
                        && matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && matches!(dest.kind, PlaceKind::Local(_))
                        && matches!(dest.ty.get(), Type::Ref(_, text, Mutability::Mut)
                            if self.module.is_string(text.get())) =>
                {
                    let PlaceKind::Local(temp) = dest.kind else {
                        unreachable!()
                    };
                    if let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind
                        && self.module.mut_string(base.ty.get())
                    {
                        // Reborrow the cell itself, not a snapshot of its value.
                        let cell = self.place(base, false)?;
                        lines.push(format!("{indent}{} = {cell};", self.local(temp)));
                        continue;
                    }
                    let current = self.place(&borrow.place, false)?;
                    let target = self.place(&borrow.place, true)?;
                    if matches!(borrow.kind, BorrowKind::TwoPhaseMut) {
                        // Keep the existing direct String method fast path.
                        self.text_targets.insert(temp, (current, target));
                    } else if let PlaceKind::Local(_) = borrow.place.kind
                        && let Some(passed) = self.cell_copy_call(temp, rest)
                    {
                        // A local lent to one call: copy it into a fresh cell, and
                        // back out once the call returns (`call_copy_backs`).
                        let cell = self.local(temp);
                        lines.push(format!("{indent}{cell} = {{ value: {current} }};"));
                        self.cell_copies.insert(passed, (cell, target));
                    } else {
                        // Explicit borrows may be assigned in either branch.
                        // Store the chosen cell at run time, not in a compile-time map.
                        let cell = Self::text_cell(&current, &target);
                        lines.push(format!("{indent}{} = {cell};", self.local(temp)));
                    }
                }
                // `*r = v` through a `&mut` scalar cell.
                StatementKind::Assign(dest, value)
                    if let PlaceKind::Projection(base, Projection::Deref) = &dest.kind
                        && Module::scalar_cell(base.ty.get()) =>
                {
                    let rhs = self.value(value, dest.ty.get())?;
                    lines.push(format!("{indent}{}.set({rhs});", self.place(base, false)?));
                }
                StatementKind::Assign(
                    dest,
                    Rvalue::Aggregate(Aggregate::Adt(adt, None, None), fields),
                ) if adt.builtin.as_deref() == Some("Tuple")
                    && !fields.is_empty()
                    && let Some((out, used, rhs)) = self.format_macro(dest, fields, rest) =>
                {
                    self.emission.split_text = true;
                    resume = position
                        + 1
                        + used
                        + self.assignment(out, &rhs?, &rest[used..], &indent, lines)?;
                }
                StatementKind::Assign(dest, value) => {
                    let rhs = self
                        .value(value, dest.ty.get())
                        .map_err(|e| match dest.kind {
                            PlaceKind::Local(slot) if self.module.bindings.fixed_arrays => {
                                format!("local {slot}: {e}")
                            }
                            _ => e,
                        })?;
                    if self.module.bindings.readable_locals
                        && Self::comparison(value)
                        && let PlaceKind::Local(temp) = dest.kind
                        && temp != 0
                        && !self.names.contains_key(&temp)
                        && self.uses.get(&temp) == Some(&2)
                        && let Some((index, next)) =
                            rest.iter().enumerate().find(|(_, s)| !ignored(&s.kind))
                        && let StatementKind::Switch(switch) = &next.kind
                        && let Scrutinee::Value(condition) = &switch.data.scrutinee
                        && condition.ty().boolean()
                        && operand_reads(condition, temp)
                    {
                        self.expressions.insert(temp, rhs);
                        self.switch(switch, depth, lines)?;
                        self.expressions.remove(&temp);
                        self.discarded.insert(temp);
                        resume = position + index + 2;
                    } else if !self.module.bindings.readable_locals
                        || !self.coalesce(dest, value, &rhs, rest)
                    {
                        resume =
                            position + 1 + self.assignment(dest, &rhs, rest, &indent, lines)?;
                    }
                }
                StatementKind::Call(step)
                    if matches!(step.dest.ty.get(), Type::Adt(adt) if self.module.std_type(adt,"core","fmt","Arguments"))
                        && let Some((out, used, rhs)) =
                            self.literal_format(&statement.kind, rest) =>
                {
                    resume = position
                        + 1
                        + used
                        + self.assignment(out, &rhs?, &rest[used..], &indent, lines)?;
                }
                StatementKind::Call(statement) => {
                    if statement
                        .on_unwind
                        .statements
                        .iter()
                        .any(|item| match &item.kind {
                            StatementKind::StorageDead(_)
                            | StatementKind::UnwindResume
                            | StatementKind::UndefinedBehavior => false,
                            StatementKind::Drop { place, kind, .. } => {
                                !self.module.dropless_closure(place.ty.get())
                                    && (!self.module.bindings.owned_collections
                                        || (self.module.owned_type(place.ty.get()).is_err()
                                            && !(kind == "Conditional"
                                                && self.module.vec_scratch(place.ty.get()))))
                            }
                            StatementKind::UnwindTerminate(_) => {
                                !self.module.bindings.owned_collections
                            }
                            _ => true,
                        })
                    {
                        return Err("unwind with cleanup is outside the subset".into());
                    }
                    if self.module.bindings.compact_locals
                        && let Some(skipped) = self.fuse_try_from(statement, rest, depth, lines)?
                    {
                        resume = position + 1 + skipped;
                        continue;
                    }
                    let dest = &statement.dest;
                    let call = if let Some(write) = self.cell_text_write(&statement.call)? {
                        lines.push(format!("{indent}{write};"));
                        "undefined".into()
                    } else {
                        self.call(&statement.call, dest.ty.get())?
                    };
                    let backs = self.call_copy_backs(&statement.call);
                    if backs.is_empty() {
                        resume =
                            position + 1 + self.assignment(dest, &call, rest, &indent, lines)?;
                    } else {
                        self.assignment(dest, &call, &[], &indent, lines)?;
                        for (cell, target) in backs {
                            lines.push(format!("{indent}{target} = {cell}.value;"));
                        }
                    }
                }
                StatementKind::Switch(switch) => {
                    if self.module.bindings.compact_locals
                        && let Some(skipped) = self.fuse_enum_switch(switch, rest, depth, lines)?
                    {
                        resume = position + 1 + skipped;
                    } else {
                        self.switch(switch, depth, lines)?;
                    }
                }
                StatementKind::Loop(body) => {
                    let first_line = lines.len();
                    let guard = if self.module.bindings.readable_locals {
                        self.loop_guard(body)?
                    } else {
                        None
                    };
                    let byte_loop::LoopGuard {
                        test,
                        start,
                        byte_bound,
                    } = guard.unwrap_or_else(|| byte_loop::LoopGuard {
                        test: "true".into(),
                        start: 0,
                        byte_bound: None,
                    });
                    lines.push(format!(
                        "{indent}$loop{}: while ({test}) {{",
                        self.loop_depth
                    ));
                    self.loop_depth += 1;
                    let body = &body.statements[start..];
                    let skip = if let Some(bound) = byte_bound {
                        self.guarded_byte_prefix(body, bound, depth + 1, lines)?
                    } else {
                        0
                    };
                    self.statements(&body[skip..], depth + 1, lines)?;
                    self.loop_depth -= 1;
                    if self.module.bindings.readable_locals
                        && lines.len() > first_line + 1
                        && lines.last()
                            == Some(&format!("{indent}  continue $loop{};", self.loop_depth))
                    {
                        lines.pop();
                    }
                    lines.push(format!("{indent}}}"));
                }
                StatementKind::Break(level) | StatementKind::Continue(level) => {
                    let target = self
                        .loop_depth
                        .checked_sub(1)
                        .and_then(|depth| depth.checked_sub(*level))
                        .ok_or("loop jump has no target")?;
                    let action = if matches!(&statement.kind, StatementKind::Break(_)) {
                        "break"
                    } else {
                        "continue"
                    };
                    lines.push(format!("{indent}{action} $loop{target};"));
                }
                StatementKind::Return => {
                    let suffix = if self.unit_return { "" } else { " v0" };
                    lines.push(format!("{indent}return{suffix};"));
                }
                StatementKind::Panic(panic) => {
                    let llbc::Function::Regular(reference) = &panic.call.func;
                    let FunctionKind::Fun(id) = reference.kind;
                    let target = lookup(&self.module.functions, id, "panic target")?;
                    if target.item_meta.lang_item.as_deref() != Some("PanicFmt") {
                        return Err("unsupported panic target".into());
                    }
                    lines.push(format!("{indent}throw new Error(\"Rust panic\");"));
                }
                StatementKind::Drop { .. } => return Err("unsupported destructor".into()),
                StatementKind::UnwindResume
                | StatementKind::UnwindTerminate(_)
                | StatementKind::UndefinedBehavior => {
                    return Err("unsupported standalone unwind or undefined behaviour".into());
                }
            }
        }
        Ok(())
    }

    /// Emit the function. An export, or a callback the host can call,
    /// checks its arguments on entry.
    fn emit(&mut self, export: Option<&str>, callback: bool) -> Result<(String, Option<String>)> {
        let Body::Structured(body) = decode(&self.decl.body)? else {
            return Err("only functions with structured LLBC bodies are supported".into());
        };
        let Locals { arg_count, locals } = body.locals;
        let by_index: BTreeMap<_, _> = locals.iter().map(|local| (local.index, local)).collect();
        self.unit_return = self.module.bindings.compact_locals
            && lookup(&by_index, 0, "return place")?.ty.get().unit();
        if self.module.bindings.owned_collections {
            count_places(&self.decl.body, &mut self.place_uses, true);
        }
        if self.module.bindings.readable_locals {
            count_places(
                &self.decl.body,
                &mut self.uses,
                self.module.bindings.compact_locals,
            );
            let mut taken = BTreeSet::new();
            let reserved = "await yield let eval arguments Error undefined enum implements interface package private protected public static class const delete function in instanceof new this throw typeof var void with null true false case catch default do else export extends finally for if import return super switch try while break continue debugger";
            for local in &locals {
                if local.index != 0
                    && let Some(name) = &local.name
                    && identifier(name).is_ok()
                    && !reserved.split_ascii_whitespace().any(|word| word == name)
                    && !name
                        .strip_prefix('v')
                        .is_some_and(|suffix| suffix.parse::<Id>().is_ok())
                    && taken.insert(name)
                {
                    self.names.insert(local.index, name.clone());
                }
            }
        }
        let args: Vec<_> = (1..=arg_count).map(|index| self.local(index)).collect();
        let mut lines = vec![format!(
            "function {}({}) {{",
            self.module.function_name(self.decl)?,
            args.join(", ")
        )];
        let mut list_guards = Vec::new();
        let typing = if export.is_some() || callback {
            let mut params = Vec::new();
            let mut borrows = Vec::new();
            let mut has_map_parameter = false;
            let mut text_cells = Vec::new();
            for (index, arg) in args.iter().enumerate() {
                let local = lookup(&by_index, index + 1, "parameter")?;
                if self.module.mut_string(local.ty.get()) {
                    self.emission.helpers.insert(Helper::Text);
                    self.emission.split_text = true;
                    lines.push(format!(
                        "  if ({arg} === null || typeof {arg} !== \"object\" || !$text({arg}.value)) throw new TypeError(\"Invalid string cell\");"
                    ));
                    for previous in &text_cells {
                        lines.push(format!(
                            "  if ({arg} === {previous}) throw new TypeError(\"Aliased string cells\");"
                        ));
                    }
                    text_cells.push(arg);
                    params.push(format!("{arg}: {{ value: string }}"));
                    continue;
                }
                if self.module.bindings.fixed_arrays
                    && let Some(parameter) =
                        self.array_parameter(local.ty.get(), arg, &mut lines, &mut borrows)
                {
                    params.push(parameter);
                    continue;
                }
                if self.module.bindings.fixed_arrays && local.ty.get().borrowed_bytes() {
                    for (previous, mutable, _) in &borrows {
                        if *mutable {
                            lines.push(format!("  $disjoint({arg}, {previous});"));
                        }
                    }
                    borrows.push((arg.clone(), false, false));
                }
                if self.module.bindings.owned_collections
                    && local.ty.get().public_type().is_none()
                    && !local.ty.get().borrowed_bytes()
                {
                    let ty = self.module.owned_public_arg(local.ty.get())?;
                    if matches!(ty, owned::OwnedType::TextMap) {
                        if callback || has_map_parameter {
                            return Err("only one borrowed opaque map is allowed on a public function; no maps in callbacks".into());
                        }
                        has_map_parameter = true;
                        self.emission.helpers.insert(Helper::TextMap);
                    }
                    // A numeric list's guard is settled once the body shows
                    // whether it sorts (see `settle_list_guards`).
                    if let owned::OwnedType::List(item) = &ty
                        && matches!(**item, owned::OwnedType::Number | owned::OwnedType::I32)
                    {
                        list_guards.push((
                            lines.len(),
                            arg.clone(),
                            **item == owned::OwnedType::I32,
                        ));
                    } else {
                        if ty.uses_validation_helpers() {
                            self.emission.helpers.insert(Helper::Text);
                        }
                        if ty.uses_list_helper() {
                            self.emission.helpers.insert(Helper::TextList);
                        }
                    }
                    let predicate = if self.module.bindings.compact_locals
                        && let owned::OwnedType::Record(id, _) = &ty
                    {
                        let record = lookup(&self.module.records, *id, "guarded record")?;
                        let name = short_name(&record.item_meta)?;
                        let guard = format!("$is_{name}${id}");
                        self.emission.owned_guards.entry(*id).or_insert_with(|| {
                            let body = ty.predicate("value", 0);
                            format!("function {guard}(value) {{\n  return {body};\n}}")
                        });
                        format!("{guard}({arg})")
                    } else {
                        ty.predicate(arg, 0)
                    };
                    lines.push(format!(
                        "  if (!({predicate})) throw new TypeError(\"Invalid Rust value\");"
                    ));
                    params.push(format!("{arg}: {}", ty.typescript()));
                    continue;
                }
                if let Type::Adt(adt) = local.ty.get()
                    && self.module.is_payload_enum(adt)
                {
                    let guard = self.enum_guard(adt)?;
                    lines.push(format!(
                        "  if (!{guard}({arg})) throw new TypeError(\"Invalid Rust value\");"
                    ));
                    params.push(format!(
                        "{}: {}",
                        identifier(local.name.as_deref().unwrap_or(arg))?,
                        self.module.enum_typescript(adt)?
                    ));
                    continue;
                }
                let ty = local.ty.get();
                if ty.unsigned("U64") {
                    self.emission.helpers.insert(Helper::U64);
                    lines.push(format!("  $u64({arg});"));
                    params.push(format!(
                        "{}: bigint",
                        identifier(local.name.as_deref().unwrap_or(arg))?
                    ));
                    continue;
                }
                if ty.unsigned("U8") {
                    // The guard returns the byte; reads keep using the parameter.
                    self.emission.helpers.insert(Helper::U8);
                    lines.push(format!("  const {arg}_u8 = $u8({arg});"));
                    params.push(format!(
                        "{}: number",
                        identifier(local.name.as_deref().unwrap_or(arg))?
                    ));
                    continue;
                }
                let (ty, validator, helper) = match (ty.public_type(), ty.scalar_guard()) {
                    (Some(public), Some((validator, helper))) => (public, validator, helper),
                    _ if ty.borrowed_bytes() => ("Uint8Array", "$bytes", Helper::Bytes),
                    _ => return Err("public inputs must be u32, i32, f64 or bool".into()),
                };
                self.emission.helpers.insert(helper);
                lines.push(format!("  {validator}({arg});"));
                params.push(format!(
                    "{}: {ty}",
                    identifier(local.name.as_deref().unwrap_or(arg))?
                ));
            }
            let ret = lookup(&by_index, 0, "return place")?.ty.get();
            let ret = if let Some(ty) = ret.public_type() {
                ty.to_owned()
            } else if self.module.bindings.owned_collections {
                let result = self.module.owned_type(ret)?;
                if matches!(result, owned::OwnedType::TextMap) {
                    if callback {
                        return Err("opaque maps cannot cross a callback boundary".into());
                    }
                    self.emission.helpers.insert(Helper::TextMap);
                }
                result.typescript()
            } else if let Type::Adt(adt) = ret {
                if self.module.is_payload_enum(adt) {
                    self.module.enum_typescript(adt)?
                } else if self.module.owned_result(adt) {
                    self.module.result_typescript(adt)?
                } else {
                    self.module.record_typescript(adt)?
                }
            } else {
                return Err("unsupported public result".into());
            };
            export.map(|export| format!("export function {export}({}): {ret};", params.join(", ")))
        } else {
            None
        };
        if self.module.bindings.scalar_core_root.as_deref()
            == Some(short_name(&self.decl.item_meta)?)
        {
            let core = crate::scalar_core::lower(self.decl)?;
            let generated = backend_js::lower_scalar_private(&core).map_err(|e| e.to_string())?;
            lines.push(format!(
                "  return {}({});",
                generated.entry_name,
                args.join(", ")
            ));
            lines.push("}".into());
            return Ok((
                format!(
                    "{}\n\n{}",
                    generated.module.source().trim_end(),
                    lines.join("\n")
                ),
                typing,
            ));
        }
        let declaration = lines.len();
        self.block(&body.body, 1, &mut lines)?;
        self.settle_list_guards(&list_guards, &mut lines);
        let local_names: Vec<_> = by_index
            .keys()
            .filter(|&&index| {
                (index == 0 || index > arg_count)
                    && !self.copies.contains_key(&index)
                    && !self.discarded.contains(&index)
                    && !self.literals.contains_key(&index)
            })
            .map(|&index| self.local(index))
            .collect();
        if !local_names.is_empty() {
            lines.insert(declaration, format!("  let {};", local_names.join(", ")));
        }
        lines.push("}".into());
        Ok((lines.join("\n"), typing))
    }
}

#[cfg(test)]
mod host_import_names {
    use super::Emission;

    #[test]
    fn stable_imports_ignore_declaration_ids_and_discovery_order() {
        let mut a = Emission::default();
        let mut b = Emission::default();
        let add = |e: &mut Emission, id, symbol| {
            e.import_host(id, true, symbol, "./host.mjs", symbol)
                .unwrap()
        };
        assert_eq!(add(&mut a, 19, "read"), "$host_read");
        assert_eq!(add(&mut a, 92, "load"), "$host_load");
        add(&mut b, 3, "load");
        add(&mut b, 8, "read");
        add(&mut b, 9, "read");
        assert_eq!(a.stable_imports, b.stable_imports);
        let names: Vec<_> = a.stable_imports.keys().map(String::as_str).collect();
        assert_eq!(names, ["$host_load", "$host_read"]);
        assert_eq!(
            a.import_host(19, false, "read", "./host.mjs", "read")
                .unwrap(),
            "$host19"
        );
    }
}

#[cfg(test)]
mod primitive_max_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn only_the_pinned_primitive_u32_global_is_folded() {
        let fixture: Value =
            serde_json::from_str(include_str!("../tests/fixtures/primitive-u32-max.json")).unwrap();
        let matches = |v: &Value| {
            let g = decode(&v[0]).unwrap();
            let d = decode(&v[1]).unwrap();
            primitive_u32_max(&g, &d)
        };
        assert!(matches(&fixture));
        for (path, wrong) in [
            (
                "/0/item_meta/name/2/Impl/Ty/skip_binder/Untagged/Scalar/Integer/Unsigned",
                json!("U8"),
            ),
            ("/0/item_meta/name/3/Ident/0", json!("MIN")),
            ("/0/def_id", json!(999)),
            ("/0/value/Untagged/kind/Call/0/kind/Fun", json!(999)),
            ("/0/item_meta/opacity", json!("Transparent")),
            ("/1/item_meta/is_local", json!(true)),
            ("/1/signature/is_unsafe", json!(true)),
            ("/1/src/GlobalInitializer/id", json!(999)),
        ] {
            let mut forged = fixture.clone();
            *forged.pointer_mut(path).unwrap() = wrong;
            assert!(!matches(&forged), "unexpectedly accepted {path}");
        }
    }
}
