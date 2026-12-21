use core_ir::*;

fn unit(op: WordOp, left: Type, right: Type) -> Function {
    Function {
        parameters: vec![left, right],
        result: Type::UInt(UInt::U32),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), left), (ValueId(1), right)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::Word32 {
                    op,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}
fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}

#[test]
fn binary_words_require_two_exact_u32_and_check_the_original_shift_count() {
    let valid = Type::UInt(UInt::U32);
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for op in [
            WordOp::And,
            WordOp::Or,
            WordOp::Xor,
            WordOp::Shl,
            WordOp::Shr,
        ] {
            for wrong in [Type::UInt(UInt::U8), Type::UInt(UInt::Usize), Type::Bool] {
                for (a, b) in [(valid, wrong), (wrong, valid)] {
                    assert!(matches!(
                        unit(op, a, b).validate(profile),
                        Err(ValidationError::TypeMismatch { .. })
                    ));
                }
            }
            let function = unit(op, valid, valid).validate(profile).unwrap();
            for a in [0u32, 1, 0x80000000, 0xaaaaaaaa, u32::MAX] {
                for b in [0u32, 1, 15, 31, 32, 33, u32::MAX] {
                    let result = match op {
                        WordOp::And => Some(a & b),
                        WordOp::Or => Some(a | b),
                        WordOp::Xor => Some(a ^ b),
                        WordOp::Shl => a.checked_shl(b),
                        WordOp::Shr => a.checked_shr(b),
                    };
                    assert_eq!(
                        function.execute(&[word(a), word(b)]),
                        result.map(word).ok_or(ExecutionError::Trap(Trap::Overflow))
                    );
                }
            }
        }
    }
}

#[test]
fn fixed_u64_shifts_check_full_count_on_both_pointer_profiles() {
    let long = Type::UInt(UInt::U64);
    let value = |n| Value::UInt {
        ty: UInt::U64,
        value: n,
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for direction in [ShiftDirection::Left, ShiftDirection::Right] {
            let shift = |left, right| {
                let mut f = unit(WordOp::Shl, left, right);
                f.result = long;
                f.blocks[0].instructions[0].operation = Operation::Shift64 {
                    direction,
                    left: ValueId(0),
                    right: ValueId(1),
                };
                f.validate(profile)
            };
            for wrong in [Type::UInt(UInt::U32), Type::UInt(UInt::Usize), Type::I32] {
                assert!(matches!(
                    shift(long, wrong),
                    Err(ValidationError::TypeMismatch { .. })
                ));
                assert!(matches!(
                    shift(wrong, long),
                    Err(ValidationError::TypeMismatch { .. })
                ));
            }
            let checked = shift(long, long).unwrap();
            for x in [0, 1, (1u64 << 53) + 1, 1u64 << 63, u64::MAX] {
                for n in [0u64, 1, 31, 32, 63, 64, 65, 1 << 32, u64::MAX] {
                    let expected = if n >= 64 {
                        Err(ExecutionError::Trap(Trap::Overflow))
                    } else {
                        Ok(value(match direction {
                            ShiftDirection::Left => x << n,
                            ShiftDirection::Right => x >> n,
                        }))
                    };
                    assert_eq!(checked.execute(&[value(x), value(n)]), expected);
                }
            }
        }
    }
}

#[test]
fn fixed_u64_xor_rejects_mixed_operands_and_keeps_high_bits() {
    let long = Type::UInt(UInt::U64);
    let value = |value| Value::UInt {
        ty: UInt::U64,
        value,
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let xor = |left, right| {
            let mut f = unit(WordOp::Xor, left, right);
            f.result = long;
            f.blocks[0].instructions[0].operation = Operation::Xor64 {
                left: ValueId(0),
                right: ValueId(1),
            };
            f.validate(profile)
        };
        for wrong in [
            Type::UInt(UInt::U8),
            Type::UInt(UInt::U32),
            Type::UInt(UInt::Usize),
            Type::I32,
            Type::Bool,
        ] {
            for (left, right) in [(long, wrong), (wrong, long)] {
                assert!(matches!(
                    xor(left, right),
                    Err(ValidationError::TypeMismatch { .. })
                ));
            }
        }
        let checked = xor(long, long).unwrap();
        for x in [0, 1, (1u64 << 53) + 1, 1u64 << 63, u64::MAX] {
            for y in [0, 1, 255, 1u64 << 48, u64::MAX] {
                assert_eq!(checked.execute(&[value(x), value(y)]), Ok(value(x ^ y)));
            }
        }
    }
}
