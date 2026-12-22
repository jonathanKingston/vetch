use core_ir::*;

fn read(index: Type, result: Type) -> Function {
    Function {
        parameters: vec![index],
        result,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), index)],
            instructions: vec![
                Instruction {
                    result: ValueId(1),
                    operation: Operation::TextVectorLiteral(vec![
                        "é!".into(),
                        "\0\"\\".into(),
                        "🍊".into(),
                    ]),
                },
                Instruction {
                    result: ValueId(2),
                    operation: Operation::VectorIndex {
                        vector: ValueId(1),
                        index: ValueId(0),
                    },
                },
            ],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}

#[test]
fn snapshots_preserve_utf8_contents_and_checked_indices() {
    let input = Type::UInt(UInt::Usize);
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let f = read(input, Type::String).validate(profile).unwrap();
        let at = |value| {
            f.execute(&[Value::UInt {
                ty: UInt::Usize,
                value,
            }])
        };
        for (i, entry) in ["é!", "\0\"\\", "🍊"].into_iter().enumerate() {
            assert_eq!(at(i as u64), Ok(Value::String(entry.into())));
        }
        for i in [3, u64::from(u32::MAX)] {
            assert_eq!(at(i), Err(ExecutionError::Trap(Trap::IndexOutOfBounds)));
        }
        assert!(read(input, Type::Str).validate(profile).is_err());
        assert!(
            read(Type::UInt(UInt::U8), Type::String)
                .validate(profile)
                .is_err()
        );
    }
}
