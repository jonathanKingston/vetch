//! Numeric operations and opaque core contracts for monomorphic LLBC.
//! Use exact BigInt arithmetic for u64. Slice indices are only admitted
//! when representable as safe JS integers.
use super::*;
use builders::pointee;

pub(super) fn array_len(ty: &V) -> Result<usize> {
    let a = &ty["Untagged"]["Array"];
    if scalar(&a[0]) != "U8" {
        return Err("expected a byte array".into());
    }
    size(&a[1])
}

impl Module<'_> {
    pub(super) fn cast(&mut self, x: &V, ty: &V) -> Result<String> {
        let a = self.operand(&x[1])?;
        match tag(&x[0]["Cast"])? {
            ("Scalar", _) => match scalar(ty) {
                "U8" => Ok(format!("Number(BigInt.asUintN(8, BigInt({a})))")),
                "Usize" => Ok(format!("$safe(Number({a}))")),
                "U64" => Ok(format!("BigInt.asUintN(64, BigInt({a}))")),
                _ => Err("unsupported integer cast".into()),
            },
            ("Unsize", _) if pointee(ty)["Untagged"].get("Slice").is_some() => Ok(a),
            ("RawPtr", _) => {
                let target = &ty["Untagged"]["RawPtr"][0];
                if scalar(target) == "U8"
                    || self.generic_size(target).is_ok()
                    || array_len(target).is_ok()
                {
                    Ok(a)
                } else {
                    Err("unsupported raw pointer cast".into())
                }
            }
            _ => Err("unsupported cast".into()),
        }
    }

    pub(super) fn binary(&mut self, x: &V, ty: &V) -> Result<String> {
        let a = self.operand(&x[1])?;
        let b = self.operand(&x[2])?;
        let (op, mode) = tag(&x[0])?;
        let width = scalar(ty);
        if ty["Untagged"]["Scalar"] == "Bool" {
            let operator = match op {
                "Eq" => "===",
                "Ne" => "!==",
                "Lt" => "<",
                "Gt" => ">",
                _ => return Err(format!("unsupported comparison {op}")),
            };
            return Ok(format!("({a} {operator} {b})"));
        }
        let operator = match op {
            "BitXor" => "^",
            "BitAnd" => "&",
            "BitOr" => "|",
            "Add" if mode == "Panic" => "+",
            "Sub" if mode == "Panic" => "-",
            "Mul" if mode == "Panic" => "*",
            "Div" if mode == "Panic" => "/",
            "Shl" if mode == "Panic" => "<<",
            "Shr" if mode == "Panic" && width == "U32" => ">>>",
            _ => return Err(format!("unsupported binary operation {op}")),
        };
        match width {
            "U32" if matches!(op, "BitXor" | "BitAnd" | "BitOr") => {
                Ok(format!("(({a} {operator} {b}) >>> 0)"))
            }
            "U32" if matches!(op, "Shl" | "Shr") => {
                Ok(format!("(({a} {operator} $shift({b}, 32)) >>> 0)"))
            }
            "U64" | "Usize" => {
                let b = if op == "Shl" {
                    format!("BigInt($shift({b}, 64))")
                } else {
                    format!("BigInt({b})")
                };
                let expr = format!("BigInt({a}) {operator} {b}");
                let checked = if op == "Shl" {
                    format!("BigInt.asUintN(64, {expr})")
                } else {
                    format!("$u64({expr})")
                };
                if width == "Usize" {
                    Ok(format!("$safe(Number({checked}))"))
                } else {
                    Ok(checked)
                }
            }
            _ => Err(format!("unsupported {width} operation {op}")),
        }
    }

    pub(super) fn core_call(&mut self, name: &str, sig: &V, args: &[String]) -> Result<String> {
        let input = &sig["inputs"][0];
        let second = &sig["inputs"][1];
        let out = &sig["output"];
        match (name, args) {
            ("core::convert::as_ref", [a])
                if bytes(pointee(pointee(input))) && bytes(pointee(out)) =>
            {
                Ok(a.clone())
            }
            ("core::slice::is_empty", [a]) => Ok(format!("({a}.length === 0)")),
            ("core::slice::len", [a]) => Ok(format!("{a}.length")),
            ("core::slice::as_ptr", [a]) => Ok(a.clone()),
            ("core::ptr::const_ptr::add", [a, n])
                if scalar(&input["Untagged"]["RawPtr"][0]) == "U8" =>
            {
                Ok(format!("$range({a}, {n}, {a}.length)"))
            }
            ("core::slice::raw::from_ref", [a]) => Ok(format!("[{a}]")),
            ("core::slice::raw::from_raw_parts", [a, n]) => {
                let elem = &pointee(out)["Untagged"]["Slice"][0];
                if scalar(elem) == "U8" {
                    return Ok(format!("$range({a}, 0, {n})"));
                }
                let stride = self.generic_size(elem).or_else(|_| array_len(elem))?;
                Ok(format!("$blocks({a}, {n}, {stride})"))
            }
            ("core::slice::index::index" | "core::slice::index::index_mut", [a, b])
                if bytes(pointee(input)) =>
            {
                match path(self.decl(second)?)?.as_str() {
                    "core::ops::range::RangeFrom" => Ok(format!("$range({a}, {b}[0], {a}.length)")),
                    "core::ops::range::RangeTo" => Ok(format!("$range({a}, 0, {b}[0])")),
                    _ => Err("unsupported slice range".into()),
                }
            }
            ("core::slice::copy_from_slice", [a, b])
                if bytes(pointee(input)) && bytes(pointee(second)) =>
            {
                Ok(format!("$copy({a}, {b})"))
            }
            ("core::slice::split_at", [a, n]) if bytes(pointee(input)) => Ok(format!(
                "[$range({a}, 0, {n}), $range({a}, {n}, {a}.length)]"
            )),
            ("core::slice::iter", [a]) => Ok(format!("{a}.values()")),
            ("core::slice::iter_mut", [a])
                if scalar(&pointee(input)["Untagged"]["Slice"][0]) == "U32" =>
            {
                Ok(format!("$mut({a})"))
            }
            ("core::slice::chunks_exact" | "core::slice::chunks_exact_mut", [a, n])
                if bytes(pointee(input)) =>
            {
                Ok(format!("$chunks({a}, {n})"))
            }
            ("core::slice::iter::into_iter", [a]) => {
                if input["Untagged"]["Ref"][2] == "Mut" {
                    Ok(format!("$mut({a})"))
                } else {
                    Ok(format!("{a}.values()"))
                }
            }
            ("core::iter::traits::iterator::Iterator::zip", [a, b]) => {
                Ok(format!("$zip({a}, {b})"))
            }
            ("core::iter::traits::collect::into_iter", [a])
                if path(self.decl(input)?)? == "core::iter::adapters::zip::Zip" =>
            {
                Ok(a.clone())
            }
            ("core::iter::adapters::zip::next" | "core::slice::iter::next", [a]) => {
                Ok(format!("$next({a})"))
            }
            ("core::convert::try_into", [a])
                if bytes(pointee(input)) && path(self.decl(out)?)? == "core::result::Result" =>
            {
                let ok = &self.decl(out)?["kind"]["Enum"][0]["fields"][0]["ty"];
                Ok(format!("$tryArray({a}, {})", array_len(ok)?))
            }
            ("core::result::unwrap", [a]) if path(self.decl(input)?)? == "core::result::Result" => {
                Ok(format!("$unwrap({a})"))
            }
            ("core::num::to_be_bytes", [a])
                if matches!((scalar(input), array_len(out)?), ("U64", 8) | ("U32", 4)) =>
            {
                Ok(format!("$be({a}, {})", array_len(out)?))
            }
            ("core::num::from_be_bytes", [a]) if scalar(out) == "U32" && array_len(input)? == 4 => {
                Ok(format!(
                    "((({a}[0]<<24) | ({a}[1]<<16) | ({a}[2]<<8) | {a}[3]) >>> 0)"
                ))
            }
            ("core::num::rotate_right", [a, b])
                if scalar(input) == "U32" && scalar(second) == "U32" =>
            {
                Ok(format!("((({a} >>> {b}) | ({a} << (32 - {b}))) >>> 0)"))
            }
            ("core::num::wrapping_add", [a, b])
                if scalar(input) == "U32" && scalar(second) == "U32" =>
            {
                Ok(format!("(({a} + {b}) >>> 0)"))
            }
            ("core::hint::unreachable_unchecked", []) => Ok("$panic()".into()),
            _ => self.builder_call(name, sig, args),
        }
    }
}
