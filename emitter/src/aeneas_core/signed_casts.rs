//! Direct signed casts carry no pointer, heap, or host authority.
use super::*;

const SHAPE: &str = "expected a direct cast between i32 and u32";

pub(super) fn target(source: c::Type, target: &Value) -> Result<c::Type> {
    match (source, target.as_str()) {
        (c::Type::I32, Some("u32")) => Ok(c::Type::UInt(c::UInt::U32)),
        (c::Type::UInt(c::UInt::U32), Some("i32")) => Ok(c::Type::I32),
        _ => Err(SHAPE.into()),
    }
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = signed_signature::direct(input, roots, SHAPE)?;
    for f in &doc.functions {
        let [source] = f.parameters.as_slice() else {
            return Err(SHAPE.into());
        };
        let ("ret", [expr]) = parts(&f.body)? else {
            return Err(SHAPE.into());
        };
        let ("cast", [ty, operand]) = parts(expr)? else {
            return Err(SHAPE.into());
        };
        if *operand != serde_json::json!(["param", 0])
            || target(source.core(), ty)? != f.result.core()
        {
            return Err(SHAPE.into());
        }
    }
    lower_scalar_document(doc, roots, Features::SignedCasts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn unsigned_input_can_only_cast_the_single_argument_to_i32() {
        let raw = json!({"version":1,"functions":[{"name":"M.decode","parameters":["u32"],
            "result":"i32","body":["ret",["cast","i32",["param",0]]]}]});
        let roots = ["M.decode".to_owned()];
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
        for (path, value) in [
            ("/parameters/0", json!("i32")),
            ("/parameters/0", json!("u8")),
            ("/result", json!("u32")),
            ("/body/1/1", json!("u32")),
            ("/body/1/2", json!(["literal", 0])),
            ("/body/1/2/1", json!(1)),
        ] {
            let mut bad = raw.clone();
            *bad["functions"][0].pointer_mut(path).unwrap() = value;
            assert!(compile(&bad).is_err(), "{path}");
        }
    }

    #[test]
    fn signed_cast_requires_the_exact_input_and_output_types_and_operation() {
        let raw = json!({"version":1,"functions":[{"name":"M.change","parameters":["i32"],
            "result":"u32","body":["ret",["cast","u32",["param",0]]]}]});
        let roots = ["M.change".to_string()];
        let bytes = serde_json::to_vec(&raw).unwrap();
        assert!(document(&bytes).is_err());
        let program = lower(&bytes, &roots).unwrap();
        assert_eq!(program.functions.len(), 1);
        program
            .functions
            .into_iter()
            .next()
            .unwrap()
            .validate(c::PointerWidth::Bits64)
            .unwrap();
        assert!(lower(&bytes, &["M.other".to_string()]).is_err());
        for (path, change) in [
            ("/parameters/0", json!("u32")),
            ("/parameters/0", json!({"vector":"i32"})),
            ("/result", json!("i32")),
            ("/body/1/1", json!("u8")),
            ("/body/1/2/1", json!(1)),
            ("/body/1/2", json!(["literal", 0])),
        ] {
            let mut changed = raw.clone();
            *changed["functions"][0].pointer_mut(path).unwrap() = change;
            assert!(
                lower(&serde_json::to_vec(&changed).unwrap(), &roots).is_err(),
                "{path}"
            );
        }
    }
}
