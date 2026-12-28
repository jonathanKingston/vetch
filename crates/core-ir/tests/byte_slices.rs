//! Scanner consumer primitives; no Rust/frontend or JS representation proof.
use core_ir::*;
fn function(operation: Operation, parameters: Vec<Type>, result: Type) -> Function {
    let id = ValueId(parameters.len());
    Function {
        blocks: vec![Block {
            parameters: parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(i, t)| (ValueId(i), t))
                .collect(),
            instructions: vec![Instruction {
                result: id,
                operation,
            }],
            terminator: Terminator::Return(id),
        }],
        parameters,
        result,
    }
}
#[test]
fn length_and_all_byte_values_under_both_explicit_profiles() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let length = function(
            Operation::ByteSliceLength(ValueId(0)),
            vec![Type::ByteSlice],
            Type::UInt(UInt::Usize),
        )
        .validate(profile)
        .unwrap();
        let get = function(
            Operation::ByteSliceGet {
                slice: ValueId(0),
                index: ValueId(1),
            },
            vec![Type::ByteSlice, Type::UInt(UInt::Usize)],
            Type::UInt(UInt::U8),
        )
        .validate(profile)
        .unwrap();
        let data = Value::bytes((0..=255).collect());
        assert_eq!(
            length.execute_with_fuel(std::slice::from_ref(&data), 10),
            Ok(Value::UInt {
                ty: UInt::Usize,
                value: 256
            })
        );
        for index in 0..256 {
            assert_eq!(
                get.execute_with_fuel(
                    &[
                        data.clone(),
                        Value::UInt {
                            ty: UInt::Usize,
                            value: index
                        }
                    ],
                    10
                ),
                Ok(Value::UInt {
                    ty: UInt::U8,
                    value: index
                })
            );
        }
        for index in [
            256,
            u32::MAX.into(),
            if profile == PointerWidth::Bits64 {
                u64::MAX
            } else {
                u32::MAX.into()
            },
        ] {
            assert_eq!(
                get.execute_with_fuel(
                    &[
                        data.clone(),
                        Value::UInt {
                            ty: UInt::Usize,
                            value: index
                        }
                    ],
                    10
                ),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
        }
        assert_eq!(
            get.execute_with_fuel(
                &[
                    Value::bytes(vec![]),
                    Value::UInt {
                        ty: UInt::Usize,
                        value: 0
                    }
                ],
                10
            ),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert!(length.execute_with_fuel(&[Value::Bool(false)], 10).is_err());
    }
}
#[test]
fn shared_copy_and_function_boundaries_keep_the_readonly_value() {
    let copy = function(
        Operation::Copy(ValueId(0)),
        vec![Type::ByteSlice],
        Type::ByteSlice,
    )
    .validate(PointerWidth::Bits64)
    .unwrap();
    let data = Value::bytes(vec![35, 32, 0, 255]);
    assert_eq!(
        copy.execute_with_fuel(std::slice::from_ref(&data), 10),
        Ok(data)
    );
}
#[test]
fn scalar_or_wrong_width_operands_never_become_slice_operations() {
    assert!(
        function(
            Operation::ByteSliceLength(ValueId(0)),
            vec![Type::Bool],
            Type::UInt(UInt::Usize)
        )
        .validate(PointerWidth::Bits64)
        .is_err()
    );
    assert!(
        function(
            Operation::ByteSliceGet {
                slice: ValueId(0),
                index: ValueId(1)
            },
            vec![Type::ByteSlice, Type::UInt(UInt::U32)],
            Type::UInt(UInt::U8)
        )
        .validate(PointerWidth::Bits64)
        .is_err()
    );
    assert!(
        function(
            Operation::Literal(Value::bytes(vec![1])),
            vec![],
            Type::ByteSlice
        )
        .validate(PointerWidth::Bits64)
        .is_err()
    );
}
#[test]
fn borrowed_views_do_not_escape_inside_owned_record_layouts() {
    let function = function(Operation::Literal(Value::Unit), vec![], Type::Unit);
    assert!(
        CompilationUnit::validate_with_records(
            vec![function],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0)
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![RecordLayout {
                fields: vec![RecordField {
                    name: "view".into(),
                    ty: Type::ByteSlice
                }]
            }]
        )
        .is_err()
    );
}

#[test]
fn slice_values_are_not_implicitly_scalar_or_equatable() {
    for operation in [
        Operation::Not(ValueId(0)),
        Operation::Cast {
            value: ValueId(0),
            target: UInt::U32,
        },
        Operation::Compare {
            ty: Type::ByteSlice,
            op: Comparison::Equal,
            left: ValueId(0),
            right: ValueId(0),
        },
    ] {
        assert!(
            function(operation, vec![Type::ByteSlice], Type::Bool)
                .validate(PointerWidth::Bits64)
                .is_err()
        );
    }
}

fn table(bytes: impl Into<std::sync::Arc<[u8]>>, index: usize) -> Operation {
    Operation::StaticByte {
        bytes: bytes.into(),
        index: ValueId(index),
    }
}

fn number(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
}

#[test]
fn static_bytes_are_immutable_and_checked_in_closed_units() {
    use std::sync::Arc;

    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let mut bytes: Arc<[u8]> = (0..=u8::MAX).rev().collect();
        let read = function(
            table(Arc::clone(&bytes), 0),
            vec![Type::UInt(UInt::U32)],
            Type::UInt(UInt::U8),
        )
        .validate(profile)
        .unwrap();
        Arc::make_mut(&mut bytes).fill(0);
        let export = Export {
            name: "lookup".into(),
            function: FunctionId(0),
        };
        let unit =
            CompilationUnit::new(vec![read], vec![export], Boundary::CheckedRustScalars).unwrap();
        let lookup = |index| unit.execute(FunctionId(0), &[number(UInt::U32, index)], 2);
        for index in 0..256 {
            assert_eq!(lookup(index), Ok(number(UInt::U8, 255 - index)));
        }
        for index in [256, u64::from(u32::MAX)] {
            assert_eq!(
                lookup(index),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
        }
        assert_eq!(
            lookup(1 << 32),
            Err(ExecutionError::ArgumentOutOfRange { index: 0 })
        );
    }
}

#[test]
fn empty_static_bytes_trap_even_when_the_result_is_discarded() {
    let word = Type::UInt(UInt::U32);
    let mut raw = function(table([], 0), vec![word], word);
    raw.blocks[0].terminator = Terminator::Return(ValueId(0));
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let read = raw.clone().validate(profile).unwrap();
        assert_eq!(
            read.execute_with_fuel(&[number(UInt::U32, 0)], 1),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
    }
}

#[test]
fn static_bytes_require_a_defined_u32_index_and_produce_u8() {
    let byte = Type::UInt(UInt::U8);
    let word = Type::UInt(UInt::U32);
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let error = |index, arg, result| {
            function(table([0xff], index), vec![arg], result)
                .validate(profile)
                .unwrap_err()
        };
        for actual in [
            byte,
            Type::UInt(UInt::Usize),
            Type::UInt(UInt::U64),
            Type::Bool,
            Type::ByteSlice,
        ] {
            assert_eq!(
                error(0, actual, byte),
                ValidationError::TypeMismatch {
                    value: ValueId(0),
                    expected: word,
                    actual
                },
            );
        }
        assert_eq!(
            error(1, word, byte),
            ValidationError::UndefinedValue(ValueId(1))
        );
        assert_eq!(
            error(0, word, word),
            ValidationError::TypeMismatch {
                value: ValueId(1),
                expected: word,
                actual: byte
            },
        );
    }
}
