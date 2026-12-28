//! Verification driver for freshly extracted scalar programs.
use core_ir::{ExecutionError, Trap, Type, UInt, Value};
use llbc_emit_js::{llbc, scalar_core};
use std::{
    error::Error,
    io::{self, BufRead},
};
fn scalar_output(value: Value) -> Result<String, Box<dyn Error>> {
    match value {
        Value::UInt { value, .. } => Ok(value.to_string()),
        Value::Bool(value) => Ok(value.to_string()),
        Value::I32(_) | Value::F64(_) => {
            Err("scalar-core-check supports only u32/bool results".into())
        }
        Value::Vector { .. } => {
            Err("scalar-core-check supports only u32/bool results; Vector result refused".into())
        }
        Value::Enum { .. } => {
            Err("scalar-core-check supports only u32/bool results; Enum result refused".into())
        }
        Value::OptionalRecord { .. }
        | Value::Option { .. }
        | Value::Result { .. }
        | Value::WireRecord { .. }
        | Value::WireVector { .. }
        | Value::OptionalWireRecord { .. } => Err(
            "scalar-core-check supports only u32/bool results; optional record result refused"
                .into(),
        ),
        Value::ByteSlice(_) => {
            Err("scalar-core-check supports only u32/bool results; ByteSlice result refused".into())
        }
        Value::String(_) => {
            Err("scalar-core-check supports only u32/bool results; String result refused".into())
        }
        Value::Str(_) => {
            Err("scalar-core-check supports only u32/bool results; Str result refused".into())
        }
        Value::Array(_) => {
            Err("scalar-core-check supports only u32/bool results; Array result refused".into())
        }
        Value::RecordRef(_) | Value::External(_) => {
            Err("scalar-core-check supports only u32/bool results; RecordRef result refused".into())
        }
        Value::Record(_) => {
            Err("scalar-core-check supports only u32/bool results; Record result refused".into())
        }
        Value::Unit => {
            Err("scalar-core-check supports only u32/bool results; Unit result refused".into())
        }
    }
}
fn run() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("usage: scalar-core-check INPUT.llbc ROOT".into());
    }
    let source: llbc::Source = serde_json::from_slice(&std::fs::read(&args[0])?)?;
    if source.charon_version != "0.1.343" || source.translated.preset != "Aeneas" {
        return Err("unexpected Charon format".into());
    }
    let roots: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| {
            d.item_meta.is_local
                && !d.item_meta.is_extern
                && d.src == "Normal"
                && d.item_meta.name.last().and_then(llbc::PathPart::ident) == Some(args[1].as_str())
        })
        .collect();
    if roots.len() != 1 {
        return Err("root must resolve uniquely".into());
    }
    let function = scalar_core::lower(roots[0])?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() != function.ir().parameters.len() {
            return Err("input arity disagrees with the scalar signature".into());
        }
        let arguments = fields
            .iter()
            .zip(&function.ir().parameters)
            .map(|(text, ty)| -> Result<_, Box<dyn Error>> {
                match ty {
                    Type::Bool => Ok(Value::Bool(text.parse()?)),
                    Type::UInt(UInt::U32) => Ok(Value::UInt {
                        ty: UInt::U32,
                        value: u64::from(text.parse::<u32>()?),
                    }),
                    _ => Err("expected a scalar u32 or bool argument".into()),
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        match function.execute(&arguments) {
            Ok(value) => println!("{}", scalar_output(value)?),
            Err(ExecutionError::Trap(Trap::Overflow | Trap::Underflow)) => println!("panic"),
            Err(error) => return Err(error.into()),
        }
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn record_output_is_an_explicit_refusal() {
        assert_eq!(
            scalar_output(Value::record(core_ir::RecordId(0), vec![]))
                .unwrap_err()
                .to_string(),
            "scalar-core-check supports only u32/bool results; Record result refused"
        );
    }
    #[test]
    fn reference_output_is_an_explicit_refusal() {
        use core_ir::*;
        let unit = CompilationUnit::validate_with_records(
            vec![Function {
                parameters: vec![],
                result: Type::Unit,
                blocks: vec![Block {
                    parameters: vec![],
                    instructions: vec![Instruction {
                        result: ValueId(0),
                        operation: Operation::Literal(Value::Unit),
                    }],
                    terminator: Terminator::Return(ValueId(0)),
                }],
            }],
            vec![Export {
                name: "noop".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![RecordLayout { fields: vec![] }],
        )
        .unwrap();
        let mut storage = unit.record_storage();
        let handle = storage
            .allocate(RecordId(0), vec![], RecordAccess::ReadWrite)
            .unwrap();
        assert_eq!(
            scalar_output(Value::RecordRef(handle))
                .unwrap_err()
                .to_string(),
            "scalar-core-check supports only u32/bool results; RecordRef result refused"
        );
    }
    #[test]
    fn array_output_is_an_explicit_refusal() {
        assert_eq!(
            scalar_output(Value::array(UInt::U8, vec![]))
                .unwrap_err()
                .to_string(),
            "scalar-core-check supports only u32/bool results; Array result refused"
        );
    }
    #[test]
    fn unit_output_is_an_explicit_refusal() {
        assert_eq!(
            scalar_output(Value::Unit).unwrap_err().to_string(),
            "scalar-core-check supports only u32/bool results; Unit result refused"
        );
        assert_eq!(scalar_output(Value::Bool(false)).unwrap(), "false");
        assert_eq!(
            scalar_output(Value::UInt {
                ty: UInt::U32,
                value: u64::from(u32::MAX)
            })
            .unwrap(),
            "4294967295"
        );
    }
}
