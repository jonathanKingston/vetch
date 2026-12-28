use core_ir::*;

fn operation(input: Type, part: CharPart) -> Function {
    Function {
        parameters: vec![input],
        result: match part {
            CharPart::CodePoint | CharPart::Only => Type::UInt(UInt::U32),
            CharPart::First | CharPart::Rest => Type::Str,
        },
        blocks: vec![Block {
            parameters: vec![(ValueId(0), input)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::StrChar {
                    view: ValueId(0),
                    part,
                },
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    }
}

#[test]
fn str_char_parts_split_at_one_scalar() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for part in [CharPart::CodePoint, CharPart::First, CharPart::Rest] {
            let f = operation(Type::Str, part).validate(profile).unwrap();
            for (text, first, rest, point) in [
                ("", "", "", 0),
                ("\0😀", "\0", "😀", 0),
                ("a\u{301}", "a", "\u{301}", 97),
                ("é🦀", "é", "🦀", 0xe9),
                ("\u{ffff}c", "\u{ffff}", "c", 0xffff),
                ("\u{10000}x", "\u{10000}", "x", 0x10000),
                ("\u{10ffff}z", "\u{10ffff}", "z", 0x10ffff),
            ] {
                let expected = match part {
                    CharPart::CodePoint | CharPart::Only => Value::UInt {
                        ty: UInt::U32,
                        value: point,
                    },
                    CharPart::First => Value::Str(first.into()),
                    CharPart::Rest => Value::Str(rest.into()),
                };
                assert_eq!(f.execute(&[Value::Str(text.into())]), Ok(expected));
            }
        }
    }
}

#[test]
fn str_char_requires_a_view() {
    for ty in [Type::UInt(UInt::U32), Type::String, Type::ByteSlice] {
        for part in [CharPart::CodePoint, CharPart::First, CharPart::Rest] {
            assert!(operation(ty, part).validate(PointerWidth::Bits64).is_err());
        }
    }
}

#[test]
fn char_argument_has_exactly_one_unicode_scalar() {
    let checked = operation(Type::Str, CharPart::Only)
        .validate(PointerWidth::Bits64)
        .unwrap();
    for text in ["", "a\u{301}", "🦀a", "\0\0"] {
        assert_eq!(
            checked.execute(&[Value::Str(text.into())]),
            Err(ExecutionError::Trap(Trap::InvalidCharacter))
        );
    }
    for ch in ['\0', 'a', 'é', '🦀', '\u{10ffff}'] {
        assert_eq!(
            checked.execute(&[Value::Str(ch.to_string().into())]),
            Ok(Value::UInt {
                ty: UInt::U32,
                value: ch.into(),
            })
        );
    }
}
