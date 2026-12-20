//! Diagnostic reference execution of a complete scalar compilation unit.
use core_ir::{ExecutionError, FunctionId, Type, UInt, Value};
use std::{
    env, fs,
    io::{self, BufRead},
};
fn record_json(
    unit: &core_ir::CompilationUnit,
    value: &Value,
) -> Result<serde_json::Value, String> {
    Ok(match value {
        Value::Result { .. } => return Err("private Result cannot cross the diagnostic ABI".into()),
        Value::Vector { elements, .. } => serde_json::Value::Array(
            elements
                .iter()
                .map(|value| record_json(unit, value))
                .collect::<Result<_, _>>()?,
        ),
        Value::Enum { discriminant, .. } => (*discriminant).into(),
        // The default emitter's `null | { value }` layout.
        Value::Option { value: None, .. } => serde_json::Value::Null,
        Value::Option {
            value: Some(value), ..
        } => serde_json::json!({ "value": record_json(unit, value)? }),
        Value::OptionalRecord { .. }
        | Value::WireRecord { .. }
        | Value::WireVector { .. }
        | Value::OptionalWireRecord { .. } => {
            return Err("optional record results require a separate diagnostic ABI".into());
        }
        Value::Array(_) => return Err("arrays require a separate diagnostic ABI".into()),
        Value::ByteSlice(_) => {
            return Err("byte slice results require a separate diagnostic ABI".into());
        }
        Value::String(value) => serde_json::Value::String(value.to_string()),
        Value::Str(_) => {
            return Err("string results require a separate diagnostic ABI".into());
        }
        Value::RecordRef(_) | Value::External(_) => {
            return Err("storage references require a separate diagnostic ABI".into());
        }
        Value::Unit => serde_json::Value::Null,
        Value::Bool(value) => (*value).into(),
        Value::I32(value) => (*value).into(),
        Value::F64(bits) => {
            let value = f64::from_bits(*bits);
            match value {
                v if v.is_nan() => "NaN".into(),
                f64::INFINITY => "Infinity".into(),
                f64::NEG_INFINITY => "-Infinity".into(),
                v if v == 0.0 && v.is_sign_negative() => "-0".into(),
                v => v.into(),
            }
        }
        Value::UInt { value, .. } => (*value).into(),
        Value::Record(value) => {
            let layout = unit
                .records()
                .get(value.record_id().0)
                .ok_or("unknown record result")?;
            if layout.fields.len() != value.fields().len() {
                return Err("malformed record result".into());
            }
            serde_json::Value::Object(
                layout
                    .fields
                    .iter()
                    .zip(value.fields())
                    .map(|(field, value)| Ok((field.name.clone(), record_json(unit, value)?)))
                    .collect::<Result<_, String>>()?,
            )
        }
    })
}
fn parse_scalar_option(
    payload: core_ir::OptionPayload,
    text: &str,
) -> Result<Value, Box<dyn std::error::Error>> {
    if !matches!(
        payload,
        core_ir::OptionPayload::I32
            | core_ir::OptionPayload::F64
            | core_ir::OptionPayload::Bool
            | core_ir::OptionPayload::UInt(UInt::U32)
    ) {
        return Err("unsupported diagnostic argument".into());
    }
    let value = if text == "none" {
        None
    } else {
        let value = text
            .strip_prefix("some:")
            .ok_or("expected none or some:VALUE")?;
        Some(parse_argument(&payload.ty(), value)?.into())
    };
    Ok(Value::Option { payload, value })
}
fn parse_hex(hex: &str, malformed: &'static str) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    if hex.len() % 2 != 0 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(malformed.into());
    }
    Ok((0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16))
        .collect::<Result<Vec<_>, _>>()?)
}

// Preserve the legacy u32 parser. Newly admitted widths retain their exact
// unsigned value for Core range checks under the explicit pointer profile.
fn parse_argument(ty: &Type, text: &str) -> Result<Value, Box<dyn std::error::Error>> {
    Ok(match ty {
        Type::Array { .. } => return Err("arrays require a separate diagnostic ABI".into()),
        Type::I32 => Value::I32(text.parse()?),
        Type::F64 => Value::F64(text.parse::<f64>()?.to_bits()),
        Type::UInt(UInt::U32) => Value::UInt {
            ty: UInt::U32,
            value: text.parse::<u32>()?.into(),
        },
        Type::UInt(ty) => Value::UInt {
            ty: *ty,
            value: text.parse::<u64>()?,
        },
        Type::ByteSlice => {
            let hex = text
                .strip_prefix("hex:")
                .ok_or("byte slice argument requires hex: prefix")?;
            Value::bytes(parse_hex(hex, "malformed byte slice hexadecimal argument")?)
        }
        Type::Bool => Value::Bool(text.parse()?),
        Type::Unit if text == "unit" => Value::Unit,
        _ => return Err("unsupported diagnostic argument".into()),
    })
}
fn parse_owned_text(text: &str) -> Result<Value, Box<dyn std::error::Error>> {
    let hex = text
        .strip_prefix("owned:")
        .ok_or("owned string argument requires owned: prefix")?;
    let bytes = parse_hex(hex, "malformed owned string hexadecimal argument")?;
    u32::try_from(bytes.len())?;
    Ok(Value::String(String::from_utf8(bytes)?.into()))
}

fn parse_borrowed_text(text: &str) -> Result<Value, Box<dyn std::error::Error>> {
    let hex = text
        .strip_prefix("str:")
        .ok_or("string slice argument requires str: prefix")?;
    let bytes = parse_hex(hex, "malformed string slice hexadecimal argument")?;
    u32::try_from(bytes.len())?;
    Ok(Value::Str(String::from_utf8(bytes)?.into()))
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1).peekable();
    let trap_kind = args.next_if(|arg| arg == "--trap-kind").is_some();
    let mode = args.next_if(|arg| {
        matches!(
            arg.as_str(),
            "--fresh-vectors"
                | "--fresh-records"
                | "--word-methods"
                | "--signed-remainder"
                | "--text-values"
        )
    });
    let [frontend, input, manifest]: [String; 3] = args.collect::<Vec<_>>().try_into().map_err(
        |_| "usage: scalar-unit-check [--trap-kind] [--fresh-vectors|--fresh-records|--word-methods|--signed-remainder|--text-values] FRONTEND INPUT MANIFEST",
    )?;
    let unit = if mode.as_deref() == Some("--text-values") {
        if frontend != "aeneas" {
            return Err("text values require Aeneas".into());
        }
        llbc_emit_js::compilation::compile_text_values(&fs::read(input)?, &fs::read(manifest)?)?
    } else if mode.as_deref() == Some("--word-methods") {
        if frontend != "aeneas" {
            return Err("word methods require Aeneas".into());
        }
        llbc_emit_js::compilation::compile_word_methods(&fs::read(input)?, &fs::read(manifest)?)?
    } else if mode.as_deref() == Some("--signed-remainder") {
        if frontend != "aeneas" {
            return Err("signed remainder requires Aeneas".into());
        }
        llbc_emit_js::compilation::compile_guarded_remainder(
            &fs::read(input)?,
            &fs::read(manifest)?,
        )?
    } else if mode.as_deref() == Some("--fresh-records") {
        if frontend != "aeneas" {
            return Err("fresh records require Aeneas".into());
        }
        llbc_emit_js::compilation::compile_fresh_records(&fs::read(input)?, &fs::read(manifest)?)?
    } else if mode.is_some() {
        if frontend != "aeneas" {
            return Err("fresh vectors require Aeneas".into());
        }
        llbc_emit_js::compilation::compile_fresh_aeneas(&fs::read(input)?, &fs::read(manifest)?)?
    } else {
        llbc_emit_js::compilation::compile(&frontend, &fs::read(input)?, &fs::read(manifest)?)?
    };
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut fields = line.split_whitespace();
        let id = fields
            .next()
            .ok_or("missing function ID")?
            .parse::<usize>()?;
        let function = unit.functions().get(id).ok_or("unknown function")?;
        let fields = fields.collect::<Vec<_>>();
        if fields.len() != function.ir().parameters.len() {
            return Err("argument arity".into());
        }
        let arguments = function
            .ir()
            .parameters
            .iter()
            .zip(fields)
            .map(|(ty, text)| {
                if *ty == Type::Str
                    && matches!(
                        unit.boundary(),
                        core_ir::Boundary::CheckedRustText | core_ir::Boundary::CheckedRustStrings
                    )
                {
                    parse_borrowed_text(text)
                } else if *ty == Type::String
                    && unit.boundary() == core_ir::Boundary::CheckedRustStrings
                {
                    parse_owned_text(text)
                } else if let Type::Option(payload) = *ty
                    && unit.boundary() == core_ir::Boundary::CheckedRustOptions
                {
                    parse_scalar_option(payload, text)
                } else {
                    parse_argument(ty, text)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        match unit.execute(FunctionId(id), &arguments, 100_000) {
            Ok(Value::Array(_)) => return Err("arrays require a separate diagnostic ABI".into()),
            Ok(Value::UInt { value, .. }) => println!("{value}"),
            Ok(Value::Bool(value)) => println!("{value}"),
            Ok(Value::Unit) => println!("unit"),
            Ok(
                value @ (Value::I32(_)
                | Value::F64(_)
                | Value::Record(_)
                | Value::Option { .. }
                | Value::Result { .. }
                | Value::String(_)
                | Value::Vector { .. }
                | Value::Enum { .. }),
            ) => {
                println!("{}", record_json(&unit, &value)?)
            }
            Ok(
                Value::OptionalRecord { .. }
                | Value::WireRecord { .. }
                | Value::WireVector { .. }
                | Value::OptionalWireRecord { .. },
            ) => {
                return Err("optional record results require a separate diagnostic ABI".into());
            }
            Ok(Value::ByteSlice(_)) => {
                return Err("byte slice results require a separate diagnostic ABI".into());
            }
            Ok(Value::Str(_)) => {
                return Err("string results require a separate diagnostic ABI".into());
            }
            Ok(Value::RecordRef(_) | Value::External(_)) => {
                return Err("storage references require a separate diagnostic ABI".into());
            }
            Err(ExecutionError::Trap(kind)) if trap_kind => println!("trap:{kind:?}"),
            Err(ExecutionError::Trap(_)) => println!("panic"),
            Err(error) => return Err(format!("reference execution: {error:?}").into()),
        }
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit check: {error}");
        std::process::exit(1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::*;

    fn identity(ty: Type, profile: PointerWidth) -> CompilationUnit {
        CompilationUnit::validate(
            vec![Function {
                parameters: vec![ty],
                result: ty,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), ty)],
                    instructions: vec![],
                    terminator: Terminator::Return(ValueId(0)),
                }],
            }],
            vec![Export {
                name: "identity".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap()
    }

    #[test]
    fn handbuilt_unsigned_arguments_keep_full_width_and_core_enforces_range() {
        for (ty, profile, maximum) in [
            (UInt::U8, PointerWidth::Bits32, 255),
            (UInt::U8, PointerWidth::Bits64, 255),
            (UInt::U32, PointerWidth::Bits32, u64::from(u32::MAX)),
            (UInt::U32, PointerWidth::Bits64, u64::from(u32::MAX)),
            (UInt::Usize, PointerWidth::Bits32, u64::from(u32::MAX)),
            (UInt::Usize, PointerWidth::Bits64, u64::MAX),
        ] {
            let unit = identity(Type::UInt(ty), profile);
            for value in [0, maximum] {
                let argument = parse_argument(&Type::UInt(ty), &value.to_string()).unwrap();
                assert_eq!(
                    unit.execute(FunctionId(0), std::slice::from_ref(&argument), 10),
                    Ok(argument)
                );
            }
            if let Some(overflow) = maximum.checked_add(1) {
                if ty == UInt::U32 {
                    let error = parse_argument(&Type::UInt(ty), &overflow.to_string()).unwrap_err();
                    let old_error = overflow.to_string().parse::<u32>().unwrap_err();
                    assert_eq!(error.to_string(), old_error.to_string());
                } else {
                    let argument = parse_argument(&Type::UInt(ty), &overflow.to_string()).unwrap();
                    assert_eq!(
                        unit.execute(FunctionId(0), &[argument], 10),
                        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
                    );
                }
            }
            for text in ["-1", "1.5", "18446744073709551616", "bigint", ""] {
                assert!(parse_argument(&Type::UInt(ty), text).is_err());
            }
        }
    }

    #[test]
    fn owned_text_is_distinct_from_borrowed_and_preserves_utf8() {
        for (raw, expected) in [("owned:", ""), ("owned:00f09f9982", "\0🙂")] {
            assert_eq!(
                parse_owned_text(raw).unwrap(),
                Value::String(expected.into())
            );
            assert!(parse_borrowed_text(raw).is_err());
        }
        for invalid in [
            "str:61",
            "61",
            "owned:c080",
            "owned:0",
            "owned:eda080",
            "owned:gg",
        ] {
            assert!(parse_owned_text(invalid).is_err());
        }
    }

    #[test]
    fn byte_slice_arguments_require_exact_hex_tokens() {
        assert_eq!(
            parse_argument(&Type::ByteSlice, "hex:").unwrap(),
            Value::bytes(vec![])
        );
        assert_eq!(
            parse_argument(&Type::ByteSlice, "hex:00fF80").unwrap(),
            Value::bytes(vec![0, 255, 128])
        );
        for bad in ["", "00", "hex:0", "hex:zz", "hex:00 01", "hex:é", "Hex:ff"] {
            assert!(
                parse_argument(&Type::ByteSlice, bad).is_err(),
                "accepted {bad}"
            );
        }
    }
    #[test]
    fn existing_bool_unit_and_record_argument_contract_is_preserved() {
        assert_eq!(
            parse_argument(&Type::Bool, "true").unwrap(),
            Value::Bool(true)
        );
        assert!(parse_argument(&Type::Bool, "1").is_err());
        assert_eq!(parse_argument(&Type::Unit, "unit").unwrap(), Value::Unit);
        assert!(parse_argument(&Type::Unit, "0").is_err());
        assert!(parse_argument(&Type::Record(RecordId(0)), "{}").is_err());
    }
}
