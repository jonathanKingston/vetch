//! Checked computations, bitwise and wrapping expressions use the existing 32-bit Core operations.
//! The ordinary path admits the u32 subset. Signed operands, signed shift
//! counts and additional wrapping methods require the checked WordBits profile.
//! That profile admits no target width, external storage, hosts or auxiliary declarations.
use super::*;
use crate::scalar_core::word_methods::Method;

const SHAPE: &str = "expected direct bitwise operations on i32 or u32 parameters";
const U32: c::Type = c::Type::UInt(c::UInt::U32);

// Mirrors wordStep and wordPipeline in the closed exporter. A literal can
// only occupy the right-hand slot. No calls, nested operands or free locals.
fn step(node: &Value, arity: usize, slot: usize) -> Result<bool> {
    let (a, b, shift) = match parts(node)? {
        ("shl" | "shr", [a, b]) => (a, b, true),
        ("mul" | "div" | "rem", [a, b]) => (a, b, false),
        ("ret", [expr]) => match parts(expr)? {
            ("bit_and" | "bit_or" | "bit_xor", [a, b]) => (a, b, false),
            _ => return Ok(false),
        },
        _ => return Ok(false),
    };
    Ok(match parts(b)? {
        ("param", [i]) => arity == 2 && *i == 1 && *a == serde_json::json!(["param", 0]),
        ("literal", [n]) => {
            n.as_u64().is_some_and(|n| u32::try_from(n).is_ok())
                && *a == serde_json::json!(["param", slot])
        }
        ("signed_literal", [n]) => {
            shift
                && n.as_i64().is_some_and(|n| i32::try_from(n).is_ok())
                && *a == serde_json::json!(["param", slot])
        }
        _ => false,
    })
}

fn pipeline(f: &Declaration) -> Result<bool> {
    if f.parameters.iter().any(|p| p.core() != U32) {
        return Ok(false);
    }
    Ok(
        match (f.parameters.len(), f.result.core(), parts(&f.body)?) {
            (1, U32, _) => step(&f.body, 1, 0)?,
            (2, U32, ("mul" | "div" | "rem", [a, b])) => {
                *a == serde_json::json!(["param", 0]) && *b == serde_json::json!(["param", 1])
            }
            (1, c::Type::Bool, ("bind", [ty, value, tail])) if ty == "u32" => {
                let ("ret", [expr]) = parts(tail)? else {
                    return Ok(false);
                };
                let ("equal", [left, literal]) = parts(expr)? else {
                    return Ok(false);
                };
                *left == serde_json::json!(["local", 0])
                    && matches!(parts(literal)?, ("literal", [n]) if n.as_u64().is_some_and(|n| u32::try_from(n).is_ok()))
                    && step(value, 1, 0)?
            }
            (2, U32, ("bind", [ty, first, rest])) if ty == "u32" => {
                let ("bind", [next, second, tail]) = parts(rest)? else {
                    return Ok(false);
                };
                let ("ret", [expr]) = parts(tail)? else {
                    return Ok(false);
                };
                next == "u32"
                    && matches!(parts(expr)?, ("bit_and" | "bit_or" | "bit_xor", [a,b])
                    if *a == serde_json::json!(["local", 0]) && *b == serde_json::json!(["local", 1]))
                    && step(first, 2, 0)?
                    && step(second, 2, 1)?
            }
            _ => false,
        },
    )
}

// The closed exporter proves a specialized Copy choice against the
// original call. No generic data or dictionaries cross into the runtime.
pub(super) fn word_choice(f: &Declaration) -> bool {
    let ty = f.result.core();
    matches!(ty, U32 | c::Type::I32 | c::Type::Bool)
        && matches!(f.parameters.as_slice(), [flag, left, right]
            if flag.core() == c::Type::Bool && left.core() == ty && right.core() == ty)
        && f.body
            == serde_json::json!([
                "branch",
                ["param", 0],
                ["ret", ["param", 1]],
                ["ret", ["param", 2]]
            ])
}

fn signed_literal(v: &Value) -> Option<i32> {
    match parts(v).ok()? {
        ("signed_literal", [n]) => i32::try_from(n.as_i64()?).ok(),
        _ => None,
    }
}

// The second checked operation must consume the successful first result.
// A signed remainder needs the separate Rust overflow witness.
fn signed_pipeline(f: &Declaration) -> Result<bool> {
    let offset = |step: &Value, input: &str| {
        matches!(parts(step), Ok(("add" | "sub", [a, b]))
            if *a == serde_json::json!([input, 0]) && signed_literal(b).is_some())
    };
    let args = |a: &Value, b: &Value| {
        *a == serde_json::json!(["param", 0]) && *b == serde_json::json!(["param", 1])
    };
    Ok(
        match (f.parameters.as_slice(), f.result.core(), parts(&f.body)?) {
            ([x, y], c::Type::Bool, ("ret", [test]))
                if x.core() == c::Type::I32 && y.core() == c::Type::I32 =>
            {
                matches!(parts(test)?, ("equal" | "less" | "less_equal", [a, b]) if args(a, b))
            }
            ([x, y], c::Type::I32, ("add" | "sub" | "mul" | "div", [a, b])) => {
                x.core() == c::Type::I32 && y.core() == c::Type::I32 && args(a, b)
            }
            ([x], c::Type::I32, ("bind", [ty, first, second])) => {
                x.core() == c::Type::I32
                    && ty == "i32"
                    && offset(first, "param")
                    && offset(second, "local")
            }
            _ => false,
        },
    )
}

// The subject is a checked i32 parameter. The caller cannot substitute
// a field read (with observable getters) for a repeated local test.
fn signed_match(f: &Declaration) -> Result<bool> {
    if !matches!(f.parameters.as_slice(),[x] if x.core()==c::Type::I32)
        || !matches!(f.result.core(), c::Type::I32 | U32)
    {
        return Ok(false);
    }
    let result_literal = |v: &Value| match f.result.core() {
        c::Type::I32 => signed_literal(v).is_some(),
        U32 => {
            matches!(parts(v), Ok(("literal", [n])) if n.as_u64().is_some_and(|x| u32::try_from(x).is_ok()))
        }
        _ => false,
    };
    let mut node = &f.body;
    let mut keys = std::collections::BTreeSet::new();
    while let ("branch", [test, yes, next]) = parts(node)? {
        let ("equal", [left, tag]) = parts(test)? else {
            return Ok(false);
        };
        let ("ret", [value]) = parts(yes)? else {
            return Ok(false);
        };
        if *left != serde_json::json!(["param", 0])
            || !result_literal(value)
            || !signed_literal(tag).is_some_and(|n| keys.insert(n))
        {
            return Ok(false);
        }
        node = next;
    }
    let ("ret", [fallback]) = parts(node)? else {
        return Ok(false);
    };
    Ok(!keys.is_empty()
        && match f.result.core() {
            c::Type::I32 => *fallback == serde_json::json!(["param", 0]),
            U32 => result_literal(fallback),
            _ => false,
        })
}

pub(super) fn direct(f: &Declaration) -> Result<()> {
    if word_choice(f) || pipeline(f)? || signed_match(f)? || signed_pipeline(f)? {
        return Ok(());
    }
    if f.result.core() == c::Type::I32 {
        let neg = serde_json::json!(["negate", ["param", 0]]);
        if matches!(f.parameters.as_slice(), [x] if x.core() == c::Type::I32)
            && let ("bind", [ty, branch, tail]) = parts(&f.body)?
            && let ("branch", [condition, yes, no]) = parts(branch)?
            && let ("not", [eq]) = parts(condition)?
            && let ("equal", [left, literal]) = parts(eq)?
            && let ("signed_literal", [n]) = parts(literal)?
            && n.as_i64().is_some_and(|x| i32::try_from(x).is_ok())
            && ty == "unit"
            && *left == serde_json::json!(["param", 0])
            && *yes == serde_json::json!(["ret", ["unit"]])
            && *no == serde_json::json!(["assert_fail"])
            && *tail == serde_json::json!(["ret", ["param", 0]])
        {
            return Ok(());
        }
        match f.parameters.as_slice() {
            [x] if x.core() == c::Type::I32 && f.body == neg => return Ok(()),
            [x, n] if x.core() == c::Type::I32 && matches!(n.core(), U32 | c::Type::I32) => {
                if let ("bind", [ty, first, tail]) = parts(&f.body)? {
                    let ("shl" | "shr", [value, count]) = parts(tail)? else {
                        return Err(SHAPE.into());
                    };
                    if ty == "i32"
                        && *first == neg
                        && *value == serde_json::json!(["local", 0])
                        && *count == serde_json::json!(["param", 1])
                    {
                        return Ok(());
                    }
                    return Err(SHAPE.into());
                }
            }
            _ => {}
        }
    }
    if let ("shl" | "shr", [value, count]) = parts(&f.body)? {
        // Shift counts may have a different signedness from the value.
        // This is a checked result node, never a total bitwise expression.
        return if matches!(f.parameters.as_slice(), [x, n]
            if matches!(x.core(), U32 | c::Type::I32)
                && matches!(n.core(), U32 | c::Type::I32)
                && f.result.core() == x.core())
            && *value == serde_json::json!(["param", 0])
            && *count == serde_json::json!(["param", 1])
        {
            Ok(())
        } else {
            Err(SHAPE.into())
        };
    }
    let ("ret", [expr]) = parts(&f.body)? else {
        return Err(SHAPE.into());
    };
    if let (tag, [a, b]) = parts(expr)?
        && let Some(method) = Method::wrapping_binary(tag)
    {
        let ty = f.result.core();
        if tag == "wrapping_sub"
            && matches!(f.parameters.as_slice(),[x] if x.core() == ty)
            && *b == serde_json::json!(["param", 0])
            && ((ty == U32 && *a == serde_json::json!(["literal", 0]))
                || (ty == c::Type::I32 && *a == serde_json::json!(["signed_literal", 0])))
        {
            return Ok(());
        }
        let rhs = if matches!(method, Method::Shift(_)) {
            U32
        } else {
            ty
        };
        return if matches!(ty, U32 | c::Type::I32)
            && matches!(f.parameters.as_slice(), [x,y] if x.core() == ty && y.core() == rhs)
            && *a == serde_json::json!(["param", 0])
            && *b == serde_json::json!(["param", 1])
        {
            Ok(())
        } else {
            Err(SHAPE.into())
        };
    }
    let arity = match parts(expr)? {
        ("bit_not", [a]) if *a == serde_json::json!(["param", 0]) => 1,
        ("bit_and" | "bit_or" | "bit_xor", [a, b])
            if *a == serde_json::json!(["param", 0]) && *b == serde_json::json!(["param", 1]) =>
        {
            2
        }
        _ => return Err(SHAPE.into()),
    };
    if !matches!(f.result, Scalar::Named(Primitive::U32 | Primitive::I32))
        || f.parameters.len() != arity
        || f.parameters.iter().any(|ty| ty.core() != f.result.core())
    {
        return Err(SHAPE.into());
    }
    Ok(())
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = signed_signature::direct(input, roots, SHAPE)?;
    // Independent checked offsets may accompany word operations. A
    // document consisting only of offsets still uses ordinary lowering.
    let mut has_word = false;
    for f in &doc.functions {
        if !offset::companion(f) {
            direct(f)?;
            has_word = true;
        }
    }
    if !has_word {
        return Err(SHAPE.into());
    }
    lower_scalar_document(doc, roots, Features::WordBits)
}

pub(super) fn shift(
    features: Features<'_>,
    tag: &str,
    left: c::ValueId,
    ty: c::Type,
    right: c::ValueId,
    count: c::Type,
) -> Result<c::Operation> {
    let op = match tag {
        "shl" => c::WordOp::Shl,
        "shr" => c::WordOp::Shr,
        _ => return Err(SHAPE.into()),
    };
    match (ty, count) {
        (U32, U32) => Ok(c::Operation::Word32 { op, left, right }),
        _ if !matches!(features, Features::WordBits) => Err("shift operands must be u32".into()),
        (U32 | c::Type::I32, U32 | c::Type::I32) => {
            Ok(c::Operation::Numeric(c::Numeric::SignedWord {
                op,
                left,
                right,
            }))
        }
        _ => Err(SHAPE.into()),
    }
}

impl Lower<'_> {
    pub(super) fn wrapping_word(
        &mut self,
        tag: &str,
        a: &Value,
        b: &Value,
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let method = Method::wrapping_binary(tag).ok_or(SHAPE)?;
        let (left, ty) = self.expression(a, frame, out)?;
        let (right, other) = self.expression(b, frame, out)?;
        if !matches!(self.features, Features::WordBits) && (ty != U32 || other != U32) {
            if matches!(method, Method::Shift(_)) {
                return Err("wrapping shift operands must be u32".into());
            }
            return Err("wrapping operands must be u32".into());
        }
        let rhs = if matches!(method, Method::Shift(_)) {
            U32
        } else {
            ty
        };
        if !matches!(ty, U32 | c::Type::I32) || other != rhs {
            return Err(SHAPE.into());
        }
        let op = method.binary(ty, left, right, |op| self.push(out, op))?;
        Ok((self.push(out, op), ty))
    }

    pub(super) fn word_bits(
        &mut self,
        tag: &str,
        args: &[Value],
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (op, a, b) = match (tag, args) {
            ("bit_and", [a, b]) => (c::WordOp::And, a, Some(b)),
            ("bit_or", [a, b]) => (c::WordOp::Or, a, Some(b)),
            ("bit_xor", [a, b]) => (c::WordOp::Xor, a, Some(b)),
            ("bit_not", [a]) => (c::WordOp::Xor, a, None),
            _ => return Err(SHAPE.into()),
        };
        let (left, ty) = self.expression(a, frame, out)?;
        let right = if let Some(b) = b {
            let (right, other) = self.expression(b, frame, out)?;
            if !matches!(self.features, Features::WordBits) && (ty != U32 || other != U32) {
                return Err("bitwise operands must be u32".into());
            }
            if other != ty {
                return Err(SHAPE.into());
            }
            right
        } else {
            if !matches!(self.features, Features::WordBits) && ty != U32 {
                return Err("bitwise not operand must be u32".into());
            }
            // Complement is XOR with all ones at the original operand width.
            let mask = match ty {
                c::Type::I32 => c::Value::I32(-1),
                U32 => c::Value::UInt {
                    ty: c::UInt::U32,
                    value: u64::from(u32::MAX),
                },
                _ => return Err(SHAPE.into()),
            };
            self.push(out, c::Operation::Literal(mask))
        };
        let operation = match ty {
            c::Type::I32 => c::Operation::Numeric(c::Numeric::SignedWord { op, left, right }),
            U32 => c::Operation::Word32 { op, left, right },
            _ => return Err(SHAPE.into()),
        };
        Ok((self.push(out, operation), ty))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn independent_offsets_require_a_word_root_and_keep_their_own_checked_arithmetic() {
        let roots = ["Math.adjust".to_string(), "Math.flip".to_string()];
        let word = |value| c::Value::UInt {
            ty: c::UInt::U32,
            value,
        };
        for (tag, edge, expected, trap) in [
            ("add", u64::from(u32::MAX), 3, c::Trap::Overflow),
            ("sub", 0, 1, c::Trap::Underflow),
        ] {
            let offset = json!({"name":roots[0],"parameters":["u32"],"result":"u32",
                "body":[tag,["param",0],["literal",1]]});
            let flip = json!({"name":roots[1],"parameters":["i32"],"result":"i32",
                "body":["ret",["bit_not",["param",0]]]});
            let input = |functions: Value| {
                serde_json::to_vec(&json!({
                    "version":1,"functions":functions
                }))
                .unwrap()
            };
            let both = input(json!([offset, flip]));
            assert!(lower(&input(json!([offset])), &roots[..1]).is_err());
            assert!(lower(&both, &roots[1..]).is_err());
            assert!(lower(&input(json!([flip, offset])), &roots).is_err());
            for width in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
                let mut functions = lower(&both, &roots).unwrap().functions.into_iter();
                let first = functions.next().unwrap().validate(width).unwrap();
                assert_eq!(first.execute(&[word(2)]), Ok(word(expected)));
                assert_eq!(
                    first.execute(&[word(edge)]),
                    Err(c::ExecutionError::Trap(trap))
                );
                let second = functions.next().unwrap().validate(width).unwrap();
                assert_eq!(second.execute(&[c::Value::I32(0)]), Ok(c::Value::I32(-1)));
            }
            for (path, wrong) in [
                ("/parameters/0", json!("i32")),
                ("/result", json!("bool")),
                ("/body/1", json!(["local", 0])),
                ("/body/2", json!(["signed_literal", 1])),
                ("/body/2/1", json!(-1)),
                ("/body/2/1", json!(1u64 << 32)),
                ("/body/0", json!("wrapping_add")),
            ] {
                let mut bad = offset.clone();
                *bad.pointer_mut(path).unwrap() = wrong;
                assert!(lower(&input(json!([bad, flip])), &roots).is_err(), "{path}");
            }
        }
    }

    #[test]
    fn signed_dispatch_preserves_distinct_tags_and_one_immutable_subject() {
        let roots = ["Fixture.classify".to_string()];
        let raw = json!({"version":1,"functions":[{"name":"Fixture.classify",
            "parameters":["i32"],"result":"i32",
            "body":["branch",["equal",["param",0],["signed_literal",i32::MIN]],
                ["ret",["signed_literal",i32::MAX]],
                ["branch",["equal",["param",0],["signed_literal",-1]],
                    ["ret",["signed_literal",0]],["ret",["param",0]]]]}]});
        let compile = |v: &Value| lower(&serde_json::to_vec(v).unwrap(), &roots);
        for width in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
            compile(&raw)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(width)
                .unwrap();
        }
        for (path, bad) in [
            ("/parameters/0", json!("u32")),
            ("/result", json!("u32")),
            ("/body/1/2/1", json!(2147483648_i64)),
            ("/body/2/1/1", json!(-2147483649_i64)),
            ("/body/3/1/2/1", json!(i32::MIN)),
            ("/body/3/1/1", json!(["param", 1])),
            ("/body/3/3", json!(["ret", ["signed_literal", 0]])),
            ("/body/2", json!(["call", "Fixture.classify", []])),
        ] {
            let mut altered = raw.clone();
            *altered["functions"][0].pointer_mut(path).unwrap() = bad;
            assert!(compile(&altered).is_err(), "{path}");
        }
    }

    #[test]
    fn signed_pipeline_checks_operands_result_and_order() {
        let roots = ["math.combine".to_string()];
        let compile = |params: Value, result: &str, body: Value| {
            let raw = json!({"version":1,"functions":[{"name":roots[0],
                "parameters":params,"result":result,"body":body}]});
            lower(&serde_json::to_vec(&raw).unwrap(), &roots)
        };
        let params = json!(["i32", "i32"]);
        for op in ["add", "sub", "mul", "div", "less", "less_equal", "equal"] {
            let cmp = matches!(op, "less" | "less_equal" | "equal");
            let ty = if cmp { "bool" } else { "i32" };
            let body = |i: u32| {
                let expr = json!([op, ["param", 0], ["param", i]]);
                if cmp { json!(["ret", expr]) } else { expr }
            };
            for width in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
                compile(params.clone(), ty, body(1))
                    .unwrap()
                    .functions
                    .into_iter()
                    .next()
                    .unwrap()
                    .validate(width)
                    .unwrap();
            }
            assert!(compile(params.clone(), ty, body(0)).is_err());
            assert!(compile(params.clone(), "u32", body(1)).is_err());
            assert!(compile(json!(["i32", "u32"]), ty, body(1)).is_err());
        }
        for op in ["rem", "signed_rem", "try_signed_rem"] {
            assert!(
                compile(
                    params.clone(),
                    "i32",
                    json!([op, ["param", 0], ["param", 1]])
                )
                .is_err()
            );
        }
        let bind = json!([
            "bind",
            "i32",
            ["sub", ["param", 0], ["signed_literal", i32::MIN]],
            ["add", ["local", 0], ["signed_literal", i32::MAX]]
        ]);
        assert!(compile(json!(["i32"]), "i32", bind.clone()).is_ok());
        for (path, bad) in [
            ("/1", json!("u32")),
            ("/2/2/1", json!(-2147483649_i64)),
            ("/3/1", json!(["param", 0])),
            ("/3/1/1", json!(1)),
            ("/3/2/1", json!(2147483648_i64)),
        ] {
            let mut forged = bind.clone();
            *forged.pointer_mut(path).unwrap() = bad;
            assert!(compile(json!(["i32"]), "i32", forged).is_err());
        }
    }

    #[test]
    fn signed_dispatch_checks_the_width_of_every_unsigned_outcome() {
        let roots = ["math.rank".to_string()];
        let raw = json!({"version":1,"functions":[{"name":"math.rank",
            "parameters":["i32"],"result":"u32",
            "body":["branch",["equal",["param",0],["signed_literal",i32::MIN]],
                ["ret",["literal",u32::MAX]],
                ["branch",["equal",["param",0],["signed_literal",-1]],
                    ["ret",["literal",0]],["ret",["literal",2147483648u32]]]]}]});
        let input = |v: &Value| serde_json::to_vec(v).unwrap();
        let compile = |v: &Value| lower(&input(v), &roots);
        assert!(super::super::lower(&input(&raw), &roots).is_err());
        for width in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
            let f = compile(&raw)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(width)
                .unwrap();
            for (n, answer) in [
                (i32::MIN, u32::MAX),
                (-1, 0),
                (0, 2147483648),
                (i32::MAX, 2147483648),
            ] {
                assert_eq!(
                    f.execute(&[c::Value::I32(n)]),
                    Ok(c::Value::UInt {
                        ty: c::UInt::U32,
                        value: u64::from(answer)
                    })
                );
            }
        }
        for (path, bad) in [
            ("/parameters/0", json!("u32")),
            ("/result", json!("i32")),
            ("/body/1/2", json!(["literal", 0])),
            ("/body/1/2/1", json!(2147483648i64)),
            ("/body/2/1/1", json!(4294967296u64)),
            ("/body/3/2/1", json!(["signed_literal", 0])),
            ("/body/3/1/2/1", json!(i32::MIN)),
            ("/body/3/1/1", json!(["param", 1])),
            ("/body/3/3/1", json!(["param", 0])),
            ("/body/3/3/1/1", json!(-1)),
            ("/body/3/3/1/1", json!(1.5)),
            ("/body/3/3", json!(["call", "math.rank", []])),
        ] {
            let mut changed = raw.clone();
            *changed["functions"][0].pointer_mut(path).unwrap() = bad;
            assert!(compile(&changed).is_err(), "{path}");
        }
    }

    #[test]
    fn word_choice_checks_both_arms_and_the_exact_signature() {
        let roots = ["Fixture.select".to_string()];
        for ty in ["bool", "u32", "i32"] {
            let raw = json!({"version":1,"functions":[{"name":"Fixture.select",
                "parameters":["bool",ty,ty],"result":ty,
                "body":["branch",["param",0],["ret",["param",1]],["ret",["param",2]]]}]});
            let program = lower(&serde_json::to_vec(&raw).unwrap(), &roots).unwrap();
            program
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap();
            for (path, bad) in [
                ("/parameters/0", json!("i32")),
                ("/parameters/1", json!("u8")),
                ("/parameters/2", json!("u8")),
                ("/result", json!("u8")),
                ("/body/1", json!(["param", 1])),
                ("/body/2", json!(["ret", ["param", 2]])),
                ("/body/3", json!(["ret", ["param", 1]])),
                ("/body/2", json!(["call", "Fixture.select", []])),
            ] {
                let mut altered = raw.clone();
                *altered["functions"][0].pointer_mut(path).unwrap() = bad;
                assert!(
                    lower(&serde_json::to_vec(&altered).unwrap(), &roots).is_err(),
                    "{path}"
                );
            }
        }
    }

    #[test]
    fn checked_negation_is_fallible_and_only_its_bound_value_feeds_the_shift() {
        let roots = ["Test.f".to_owned()];
        let trap = c::ExecutionError::Trap(c::Trap::Overflow);
        let neg = json!(["negate", ["param", 0]]);
        let function = |params: Value, body: Value| {
            serde_json::to_vec(&json!({"version":1,"functions":[{"name":"Test.f",
                "parameters":params,"result":"i32","body":body}]}))
            .unwrap()
        };
        let validate = |bytes: &[u8]| {
            assert!(super::super::lower(bytes, &roots).is_err());
            lower(bytes, &roots)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap()
        };
        let direct = validate(&function(json!(["i32"]), neg.clone()));
        for x in [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX] {
            assert_eq!(
                direct.execute(&[c::Value::I32(x)]),
                x.checked_neg().map(c::Value::I32).ok_or(trap.clone())
            );
        }
        for tag in ["shl", "shr"] {
            let body = json!(["bind", "i32", neg, [tag, ["local", 0], ["param", 1]]]);
            for count in ["u32", "i32"] {
                let f = validate(&function(json!(["i32", count]), body.clone()));
                for x in [i32::MIN, -15, 0, 15, i32::MAX] {
                    for n in [0u32, 1, 31, 32, u32::MAX] {
                        let expected = x.checked_neg().and_then(|v| {
                            if tag == "shr" {
                                v.checked_shr(n)
                            } else {
                                v.checked_shl(n)
                            }
                        });
                        let arg = if count == "i32" {
                            c::Value::I32(n as i32)
                        } else {
                            c::Value::UInt {
                                ty: c::UInt::U32,
                                value: n.into(),
                            }
                        };
                        assert_eq!(
                            f.execute(&[c::Value::I32(x), arg]),
                            expected.map(c::Value::I32).ok_or(trap.clone())
                        );
                    }
                }
            }
            for (path, replacement) in [
                ("/1", json!("u32")),
                ("/2/0", json!("bit_not")),
                ("/2/1", json!(["param", 1])),
                ("/3/1", json!(["param", 0])),
                ("/3/2", json!(["local", 0])),
            ] {
                let mut bad = body.clone();
                *bad.pointer_mut(path).unwrap() = replacement;
                assert!(
                    lower(&function(json!(["i32", "u32"]), bad), &roots).is_err(),
                    "{path}"
                );
            }
        }
    }

    #[test]
    fn checked_word_steps_preserve_failure_order_and_unsigned_results() {
        let roots = ["Test.compute".to_string()];
        let checked = |body: Value| {
            let raw = json!({"version":1,"functions":[{"name":"Test.compute",
                "parameters":["u32","u32"],"result":"u32","body":body}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            assert!(super::super::lower(&bytes, &roots).is_err());
            lower(&bytes, &roots)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap()
        };
        let word = |n: u32| c::Value::UInt {
            ty: c::UInt::U32,
            value: n.into(),
        };
        let trap = |kind| Err(c::ExecutionError::Trap(kind));
        for (op, ok, bad, error) in [
            (
                "mul",
                (65535, 65537, u32::MAX),
                (65536, 65536),
                c::Trap::Overflow,
            ),
            (
                "div",
                (u32::MAX, 2, 2147483647),
                (1, 0),
                c::Trap::DivisionByZero,
            ),
            ("rem", (u32::MAX, 2, 1), (0, 0), c::Trap::DivisionByZero),
        ] {
            let f = checked(json!([op, ["param", 0], ["param", 1]]));
            assert_eq!(f.execute(&[word(ok.0), word(ok.1)]), Ok(word(ok.2)));
            assert_eq!(f.execute(&[word(bad.0), word(bad.1)]), trap(error));
        }
        for (first, second, expected) in [
            ("div", "shl", c::Trap::DivisionByZero),
            ("shl", "rem", c::Trap::Overflow),
        ] {
            let step = |op: &str, slot| {
                if op == "shl" {
                    json!([op, ["param", slot], ["signed_literal", -1]])
                } else {
                    json!([op, ["param", slot], ["literal", 0]])
                }
            };
            let f = checked(json!([
                "bind",
                "u32",
                step(first, 0),
                [
                    "bind",
                    "u32",
                    step(second, 1),
                    ["ret", ["bit_xor", ["local", 0], ["local", 1]]]
                ]
            ]));
            assert_eq!(f.execute(&[word(1), word(2)]), trap(expected));
        }
    }

    #[test]
    fn wrapping_negation_uses_typed_zero_and_only_one_argument() {
        let roots = ["Test.neg".to_string()];
        let word = |x: u32| c::Value::UInt {
            ty: c::UInt::U32,
            value: u64::from(x),
        };
        for (ty, literal, input, expected) in [
            (
                "i32",
                "signed_literal",
                c::Value::I32(i32::MIN),
                c::Value::I32(i32::MIN),
            ),
            (
                "i32",
                "signed_literal",
                c::Value::I32(i32::MAX),
                c::Value::I32(-i32::MAX),
            ),
            ("u32", "literal", word(1), word(u32::MAX)),
            ("u32", "literal", word(u32::MAX), word(1)),
        ] {
            let raw = json!({"version":1,"functions":[{"name":"Test.neg","parameters":[ty],"result":ty,
                "body":["ret",["wrapping_sub",[literal,0],["param",0]]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            let ordinary = super::super::lower(&bytes, &roots);
            if ty == "u32" {
                assert_eq!(
                    ordinary.unwrap()[0].execute(std::slice::from_ref(&input)),
                    Ok(expected.clone())
                );
            } else {
                assert!(ordinary.is_err());
            }
            let f = lower(&bytes, &roots)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap();
            assert_eq!(f.execute(&[input]), Ok(expected));
            for (path, change) in [
                ("/parameters", json!([ty, ty])),
                ("/body/1/0", json!("wrapping_add")),
                ("/body/1/0", json!("wrapping_neg")),
                (
                    "/body/1/1/0",
                    json!(if ty == "i32" {
                        "literal"
                    } else {
                        "signed_literal"
                    }),
                ),
                ("/body/1/1/1", json!(1)),
                ("/body/1/2", json!(["param", 1])),
            ] {
                let mut bad = raw.clone();
                *bad["functions"][0].pointer_mut(path).unwrap() = change;
                assert!(
                    lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                    "{path}"
                );
            }
        }
    }

    #[test]
    fn wrapping_only_masks_shift_counts_and_rejects_wrong_domains() {
        let roots = ["Test.wrap".to_string()];
        let uint = |x: u32| c::Value::UInt {
            ty: c::UInt::U32,
            value: u64::from(x),
        };
        for (op, rhs, right, expected) in [
            ("wrapping_add", "i32", c::Value::I32(-1), i32::MAX),
            ("wrapping_sub", "i32", c::Value::I32(1), i32::MAX),
            ("wrapping_mul", "i32", c::Value::I32(2), 0),
            ("wrapping_shl", "u32", uint(32), i32::MIN),
            ("wrapping_shr", "u32", uint(u32::MAX), -1),
        ] {
            let raw = json!({"version":1,"functions":[{"name":"Test.wrap",
                "parameters":["i32",rhs],"result":"i32","body":["ret",[op,["param",0],["param",1]]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            assert!(super::super::lower(&bytes, &roots).is_err());
            let f = lower(&bytes, &roots)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap();
            assert_eq!(
                f.execute(&[c::Value::I32(i32::MIN), right]),
                Ok(c::Value::I32(expected))
            );
            for (path, change) in [
                (
                    "/parameters/1",
                    json!(if rhs == "i32" { "u32" } else { "i32" }),
                ),
                ("/body/1/0", json!("checked_add")),
                ("/body/1/0", json!("wrapping_neg")),
                ("/body/1/0", json!("shl")),
                ("/body/1/2", json!(["param", 0])),
            ] {
                let mut bad = raw.clone();
                *bad["functions"][0].pointer_mut(path).unwrap() = change;
                assert!(
                    lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                    "{path}"
                );
            }
        }
    }

    #[test]
    fn shifts_check_each_count_before_masking_and_preserve_left_signedness() {
        let roots = ["Test.shift".to_string()];
        let word = |value| c::Value::UInt {
            ty: c::UInt::U32,
            value: u64::from(value),
        };
        for ty in ["u32", "i32"] {
            for count in ["u32", "i32"] {
                for op in ["shl", "shr"] {
                    let raw = json!({"version":1,"functions":[{"name":"Test.shift",
                        "parameters":[ty, count],"result":ty,"body":[op,["param",0],["param",1]]}]});
                    let bytes = serde_json::to_vec(&raw).unwrap();
                    let ordinary = super::super::lower(&bytes, &roots);
                    assert_eq!(ordinary.is_ok(), ty == "u32" && count == "u32");
                    let f = lower(&bytes, &roots)
                        .unwrap()
                        .functions
                        .into_iter()
                        .next()
                        .unwrap()
                        .validate(c::PointerWidth::Bits64)
                        .unwrap();
                    for n in [0u32, 1, 31, 32, 33, 1 << 31, u32::MAX] {
                        let a = if ty == "i32" {
                            c::Value::I32(-3)
                        } else {
                            word(u32::MAX - 2)
                        };
                        let b = if count == "i32" {
                            c::Value::I32(n as i32)
                        } else {
                            word(n)
                        };
                        let expected = match (ty, op) {
                            ("i32", "shl") => (-3i32).checked_shl(n).map(c::Value::I32),
                            ("i32", _) => (-3i32).checked_shr(n).map(c::Value::I32),
                            (_, "shl") => (u32::MAX - 2).checked_shl(n).map(word),
                            _ => (u32::MAX - 2).checked_shr(n).map(word),
                        };
                        let outcome = expected.ok_or(c::ExecutionError::Trap(c::Trap::Overflow));
                        let args = [a, b];
                        assert_eq!(f.execute(&args), outcome);
                        if let Ok(ordinary) = &ordinary {
                            assert_eq!(ordinary[0].execute(&args), outcome);
                        }
                    }
                    for (path, change) in [
                        ("/parameters/1", json!("u8")),
                        ("/result", json!(if ty == "i32" { "u32" } else { "i32" })),
                        ("/body/2", json!(["param", 0])),
                        ("/body", json!(["ret", raw["functions"][0]["body"]])),
                    ] {
                        let mut bad = raw.clone();
                        *bad["functions"][0].pointer_mut(path).unwrap() = change;
                        assert!(
                            lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                            "{path}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn unsigned_wrapping_shifts_match_in_both_profiles() {
        let roots = ["Test.wrap".to_string()];
        let word = |x: u32| c::Value::UInt {
            ty: c::UInt::U32,
            value: u64::from(x),
        };
        for op in ["wrapping_shl", "wrapping_shr"] {
            let mut raw = json!({"version":1,"functions":[{"name":"Test.wrap",
                "parameters":["u32","u32"],"result":"u32",
                "body":["ret",[op,["param",0],["param",1]]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            let ordinary = super::super::lower(&bytes, &roots).unwrap();
            let extended = lower(&bytes, &roots)
                .unwrap()
                .functions
                .into_iter()
                .next()
                .unwrap()
                .validate(c::PointerWidth::Bits64)
                .unwrap();
            for f in [&ordinary[0], &extended] {
                for n in [0, 1, 31, 32, 33, 64, u32::MAX] {
                    let x = 0x8000_0003u32;
                    let expected = if op == "wrapping_shl" {
                        x.wrapping_shl(n)
                    } else {
                        x.wrapping_shr(n)
                    };
                    assert_eq!(f.execute(&[word(x), word(n)]), Ok(word(expected)));
                }
            }
            raw["functions"][0]["parameters"][1] = json!("i32");
            let bad = serde_json::to_vec(&raw).unwrap();
            assert!(super::super::lower(&bad, &roots).is_err());
            assert!(lower(&bad, &roots).is_err());
        }
    }

    #[test]
    fn ordinary_word_operations_do_not_admit_the_extended_profile() {
        let roots = ["Test.wrap".to_string()];
        for op in [
            "wrapping_add",
            "wrapping_sub",
            "wrapping_mul",
            "wrapping_shl",
            "wrapping_shr",
        ] {
            let raw = json!({"version":1,"functions":[{"name":"Test.wrap",
                "parameters":["u32","u32"],"result":"u32","body":["ret",[op,["param",0],["param",1]]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            assert!(lower(&bytes, &roots).is_ok(), "{op}");
            assert_eq!(
                super::super::lower(&bytes, &roots).is_ok(),
                matches!(
                    op,
                    "wrapping_add" | "wrapping_sub" | "wrapping_shl" | "wrapping_shr"
                ),
                "{op}"
            );
        }
        for op in ["shift_left", "shift_right"] {
            let raw = json!({"version":1,"functions":[{"name":"Test.wrap",
                "parameters":["u32","u32"],"result":"u32","body":[op,["param",0],["param",1]]}]});
            let bytes = serde_json::to_vec(&raw).unwrap();
            assert!(lower(&bytes, &roots).is_err());
            assert!(super::super::lower(&bytes, &roots).is_err());
        }
    }

    #[test]
    fn direct_bits_preserve_operand_order_width_and_root_scope() {
        let roots = ["Test.bits".to_string()];
        for ty in ["u32", "i32"] {
            for op in ["bit_and", "bit_or", "bit_xor", "bit_not"] {
                let (parameters, expr) = if op == "bit_not" {
                    (json!([ty]), json!([op, ["param", 0]]))
                } else {
                    (json!([ty, ty]), json!([op, ["param", 0], ["param", 1]]))
                };
                let raw = json!({"version":1,"functions":[{"name":"Test.bits","parameters":parameters,"result":ty,"body":["ret",expr]}]});
                let bytes = serde_json::to_vec(&raw).unwrap();
                let ordinary = super::super::lower(&bytes, &roots);
                assert_eq!(ordinary.is_ok(), ty == "u32");
                assert!(super::super::lower_signed_casts(&bytes, &roots).is_err());
                for target in [json!(null), json!(64)] {
                    let mut annotated = raw.clone();
                    annotated["source_target"] = target;
                    assert!(lower(&serde_json::to_vec(&annotated).unwrap(), &roots).is_err());
                }
                let program = lower(&bytes, &roots).unwrap();
                assert_eq!(program.functions.len(), 1);
                let f = program
                    .functions
                    .into_iter()
                    .next()
                    .unwrap()
                    .validate(c::PointerWidth::Bits64)
                    .unwrap();
                if let Ok(ordinary) = ordinary {
                    let word = |v: u32| c::Value::UInt {
                        ty: c::UInt::U32,
                        value: u64::from(v),
                    };
                    let (x, y) = (0x8000_ff01u32, 0x5fff_0800u32);
                    let args = [word(x), word(y)];
                    let input = &args[..if op == "bit_not" { 1 } else { 2 }];
                    let expected = word(match op {
                        "bit_and" => x & y,
                        "bit_or" => x | y,
                        "bit_xor" => x ^ y,
                        "bit_not" => !x,
                        _ => unreachable!(),
                    });
                    assert_eq!(ordinary[0].execute(input), Ok(expected.clone()));
                    assert_eq!(f.execute(input), Ok(expected));
                }
                assert!(lower(&bytes, &["Test.other".into()]).is_err());
                for (path, change) in [
                    ("/parameters/0", json!("u8")),
                    ("/result", json!("bool")),
                    ("/body/1/0", json!("not")),
                    ("/body/1/1", json!(["param", 1])),
                    ("/body/1/1", json!(["literal", 1])),
                ] {
                    let mut bad = raw.clone();
                    *bad["functions"][0].pointer_mut(path).unwrap() = change;
                    assert!(
                        lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                        "{path}"
                    );
                }
            }
        }
    }
}
