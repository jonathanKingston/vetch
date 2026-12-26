use core_ir::*;

fn display(types: &[Type], parts: Vec<DisplayPart>) -> Function {
    let out = ValueId(types.len());
    Function {
        parameters: types.to_vec(),
        result: Type::String,
        blocks: vec![Block {
            parameters: types
                .iter()
                .enumerate()
                .map(|(i, &ty)| (ValueId(i), ty))
                .collect(),
            instructions: vec![Instruction {
                result: out,
                operation: Operation::FormatDisplay(parts),
            }],
            terminator: Terminator::Return(out),
        }],
    }
}

#[test]
fn primitive_display_respects_order_and_text() {
    use DisplayPart::{Argument, Text};
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let f = display(
            &[Type::I32, Type::UInt(UInt::U32), Type::Bool, Type::Str],
            vec![
                Argument(ValueId(1)),
                Argument(ValueId(0)),
                Text(" × ".into()),
                Argument(ValueId(3)),
                Argument(ValueId(2)),
            ],
        )
        .validate(profile)
        .unwrap();
        let args = [
            Value::I32(i32::MIN),
            Value::UInt {
                ty: UInt::U32,
                value: u32::MAX.into(),
            },
            Value::Bool(false),
            Value::Str("🦀".into()),
        ];
        assert_eq!(
            f.execute(&args),
            Ok(Value::String("4294967295-2147483648 × 🦀false".into()))
        );
    }
}

#[test]
fn primitive_display_refuses_implicit_conversion_and_unknown_values() {
    use DisplayPart::Argument;
    for ty in [Type::Unit, Type::UInt(UInt::U64), Type::F64, Type::String] {
        assert!(matches!(
            display(&[ty], vec![Argument(ValueId(0))]).validate(PointerWidth::Bits64),
            Err(ValidationError::ExpectedDisplayArgument(ValueId(0)))
        ));
    }
    assert!(
        display(&[Type::Bool], vec![Argument(ValueId(1))])
            .validate(PointerWidth::Bits64)
            .is_err()
    );
}
