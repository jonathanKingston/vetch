use core_ir::*;

fn block(result: ValueId, instructions: Vec<Instruction>) -> Block {
    Block {
        parameters: vec![],
        instructions,
        terminator: Terminator::Return(result),
    }
}

#[test]
fn primitive_constructors_check_width_order_and_repetition_budget() {
    let byte = Type::UInt(UInt::U8);
    let word = Type::UInt(UInt::U32);
    let elem = VectorElement::UInt(UInt::U8);
    let make = |operation| Function {
        parameters: vec![byte, byte, word],
        result: Type::Vector(elem),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), byte), (ValueId(1), byte), (ValueId(2), word)],
            instructions: vec![Instruction {
                result: ValueId(3),
                operation,
            }],
            terminator: Terminator::Return(ValueId(3)),
        }],
    };
    let a = Value::UInt {
        ty: UInt::U8,
        value: 255,
    };
    let b = Value::UInt {
        ty: UInt::U8,
        value: 0,
    };
    let args = |value| {
        [
            a.clone(),
            b.clone(),
            Value::UInt {
                ty: UInt::U32,
                value,
            },
        ]
    };
    let list = |i| {
        make(Operation::VectorLiteral {
            element: UInt::U8,
            values: vec![ValueId(1), ValueId(i), ValueId(1)],
        })
    };
    let repeated = |i| {
        make(Operation::VectorRepeat {
            element: UInt::U8,
            value: ValueId(0),
            count: ValueId(i),
        })
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        assert!(list(2).validate(profile).is_err());
        assert!(repeated(1).validate(profile).is_err());
        let checked = list(0).validate(profile).unwrap();
        assert_eq!(
            checked.execute(&args(0)),
            Ok(Value::vector(elem, vec![b.clone(), a.clone(), b.clone()]))
        );
        let checked = repeated(2).validate(profile).unwrap();
        for n in [0, 1, 3] {
            assert_eq!(
                checked.execute_with_fuel(&args(n), 20),
                Ok(Value::vector(elem, vec![a.clone(); n as usize]))
            );
        }
        assert_eq!(
            checked.execute_with_fuel(&args(u32::MAX.into()), 20),
            Err(ExecutionError::StepLimit)
        );
    }
}

#[test]
fn validates_the_element_tag_even_for_empty_and_unused_vectors() {
    let element = VectorElement::UInt(UInt::Usize);
    let constructor = Function {
        parameters: vec![],
        result: Type::Vector(element),
        blocks: vec![block(
            ValueId(0),
            vec![Instruction {
                result: ValueId(0),
                operation: Operation::VectorEmpty(element),
            }],
        )],
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let checked = constructor.clone().validate(profile).unwrap();
        assert_eq!(checked.execute(&[]), Ok(Value::vector(element, vec![])));
    }
    let mut bad = constructor;
    bad.result = Type::Bool;
    bad.blocks[0].instructions[0].operation =
        Operation::VectorEmpty(VectorElement::Record(RecordId(8)));
    bad.blocks[0].instructions.push(Instruction {
        result: ValueId(1),
        operation: Operation::Literal(Value::Bool(true)),
    });
    bad.blocks[0].terminator = Terminator::Return(ValueId(1));
    assert_eq!(
        bad.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::UnknownRecord(RecordId(8))
    );
}

fn identity(element: VectorElement, profile: PointerWidth) -> ValidatedFunction {
    let vector = Type::Vector(element);
    Function {
        parameters: vec![vector],
        result: vector,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), vector)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    }
    .validate(profile)
    .unwrap()
}

#[test]
fn interpreter_checks_every_vector_payload_under_the_explicit_profile() {
    let string = identity(VectorElement::String, PointerWidth::Bits64);
    assert!(matches!(
        string.execute(&[Value::vector(
            VectorElement::String,
            vec![Value::Str("same contents".into())]
        )]),
        Err(ExecutionError::ArgumentShape { index: 0 })
    ));
    assert!(matches!(
        string.execute(&[Value::vector(VectorElement::Bool, vec![])]),
        Err(ExecutionError::ArgumentType { index: 0, .. })
    ));
    let element = VectorElement::UInt(UInt::Usize);
    let value = Value::vector(
        element,
        vec![Value::UInt {
            ty: UInt::Usize,
            value: u64::MAX,
        }],
    );
    assert!(
        identity(element, PointerWidth::Bits32)
            .execute(std::slice::from_ref(&value))
            .is_err()
    );
    assert_eq!(
        identity(element, PointerWidth::Bits64).execute(std::slice::from_ref(&value)),
        Ok(value)
    );
}
