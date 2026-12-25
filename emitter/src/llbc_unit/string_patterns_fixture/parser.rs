use super::*;

// Observe a private optional parse result through a scalar/text adapter.
// The parser and all its callees are still lowered from the original LLBC.
fn observe(source: &l::Source, name: &str, path: &[usize]) -> (c::CompilationUnit, c::FunctionId) {
    use crate::llbc_unit::revised_todo_leaves_fixture::inst;
    use c::{
        Block, BlockId, Edge, Function, FunctionId, Operation as Op, Terminator as End, Type,
        ValueId as Id,
    };
    let mut p = lower(source, name).unwrap();
    let Type::OptionalRecord(record) = p.functions[0].result else {
        panic!("expected a private optional product")
    };
    let mut ty = Type::Record(record);
    let mut fields = vec![];
    let mut at = 2;
    for &field in path {
        let Type::Record(layout) = ty else { panic!() };
        ty = p.records[layout.0].fields[field].ty;
        fields.push(inst(
            at + 1,
            Op::RecordField {
                record: Id(at),
                field,
            },
        ));
        at += 1;
    }
    let payload = c::OptionPayload::of(ty).unwrap();
    fields.push(inst(at + 1, Op::OptionSome(Id(at))));
    let adapter = FunctionId(p.functions.len());
    let edge = |n| Edge {
        target: BlockId(n),
        arguments: vec![],
    };
    p.functions.push(Function {
        parameters: vec![Type::Str],
        result: Type::Option(payload),
        blocks: vec![
            Block {
                parameters: vec![(Id(0), Type::Str)],
                instructions: vec![inst(
                    1,
                    Op::Call {
                        function: FunctionId(0),
                        arguments: vec![Id(0)],
                    },
                )],
                terminator: End::MatchOptionalRecord {
                    option: Id(1),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(Id(2), Type::Record(record))],
                instructions: fields,
                terminator: End::Return(Id(at + 1)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(at + 2, Op::OptionNone(payload))],
                terminator: End::Return(Id(at + 2)),
            },
        ],
    });
    (
        c::CompilationUnit::validate_with_hosts(
            p.functions,
            vec![c::Export {
                name: "run".into(),
                function: adapter,
            }],
            c::Boundary::CheckedRustText,
            source.translated.pointer_width().unwrap(),
            p.records,
            p.enums,
            vec![],
        )
        .unwrap(),
        adapter,
    )
}
fn verify_parser(source: &l::Source, name: &str, cases: &[(String, Option<(Value, String)>)]) {
    for field in 0..2 {
        let (unit, adapter) = observe(source, name, &[field]);
        let payload = if field == 0 && name != "decode_text" {
            c::OptionPayload::UInt(c::UInt::U32)
        } else {
            c::OptionPayload::String
        };
        let mut expected = vec![];
        for (input, pair) in cases {
            let result = pair
                .as_ref()
                .map(|(a, b)| if field == 0 { a.clone() } else { json!(b) });
            let value = result.as_ref().map(|v| {
                std::sync::Arc::new(if let Some(s) = v.as_str() {
                    c::Value::String(s.into())
                } else {
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: v.as_u64().unwrap(),
                    }
                })
            });
            assert_eq!(
                unit.execute(adapter, &[c::Value::Str(input.as_str().into())], 1_000_000)
                    .unwrap(),
                c::Value::Option { payload, value },
                "{input:?}"
            );
            expected.push(json!([input, result.map(|value| json!({"value":value}))]));
        }
        node(&unit, expected);
    }
}
#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn borrowed_text_and_owned_remainder() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut cases = vec![];
    for input in [
        "",
        "🚀",
        "\"\\",
        "a\\\"b",
        "\\\n",
        "\u{0}\u{1f}\r",
        "$&",
        "\\\\\\",
        "💡e\u{301}",
        "\\\"\\\\\"",
    ] {
        for rest in ["", ",\"next\":12", "🚀\\"] {
            cases.push((
                serde_json::to_string(input).unwrap() + rest,
                Some((json!(input), rest.to_owned())),
            ));
        }
    }
    for s in [
        "",
        "bad",
        "\"",
        "\"\\\"",
        "\"\\q\"",
        "\"\\u000A\"",
        "\"\\/\"",
        "\"\\uD800\"",
    ] {
        cases.push((s.to_owned(), None))
    }
    verify_parser(&source, "decode_text", &cases);
    verify_parser(
        &source,
        "decode_bool",
        &[
            ("true".into(), Some((json!(1), "".into()))),
            ("false🚀".into(), Some((json!(0), "🚀".into()))),
            ("".into(), None),
            ("False".into(), None),
        ],
    );
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn checked_number_tail() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut cases = vec![];
    for input in [
        "",
        "x",
        "0",
        "0🚀",
        "00",
        "01",
        "13]",
        "1090807\0",
        "10e1",
        "4294967295🚀",
        "42949672950,",
        "4294967300",
        "12345",
        "4294967295.",
        "4294967296",
        "12345678901234",
        "１２3",
    ] {
        let count = input.bytes().take_while(u8::is_ascii_digit).count();
        let (digits, rest) = input.split_at(count);
        let result = digits
            .parse::<u32>()
            .ok()
            .filter(|_| count == 1 || !digits.starts_with('0'))
            .map(|n| (json!(n), rest.to_owned()));
        cases.push((input.to_owned(), result));
    }
    verify_parser(&source, "decode_number", &cases);
}

// Decode all three nested task fields and the disjoint borrowed remainder.
// No record or borrowed parameter is added to the public LLBC boundary.
#[test]
#[ignore = "requires the original revised Charon artifact"]
fn partial_task_product() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut cases = vec![];
    for (id, completed, title) in [
        (0, true, ""),
        (42, false, "a💡\"\\e\u{301}"),
        (u32::MAX, true, "\n\u{0}"),
    ] {
        for suffix in ["", ",{}", "]}", "💡\\"] {
            let text = format!(
                r#"{{"id":{id},"completed":{completed},"title":{}}}{suffix}"#,
                json!(title)
            );
            cases.push((
                text,
                Some([json!(id), json!(completed), json!(title), json!(suffix)]),
            ));
        }
    }
    for invalid in [
        "",
        "{}",
        "{\"id\":01",
        r#"{"id":2,"completed":true,"title":"q""#,
        r#"{"id":4294967296,"completed":false,"title":"q"}"#,
        r#"{"id":1,"completed":false,"title":"\q"}"#,
    ] {
        cases.push((invalid.to_owned(), None));
    }
    for (index, path) in [&[0, 0][..], &[0, 1], &[0, 2], &[1]]
        .into_iter()
        .enumerate()
    {
        let (unit, adapter) = observe(&source, "decode_task", path);
        let mut expected = vec![];
        for (input, task) in &cases {
            let result = task.as_ref().map(|row| row[index].clone());
            let actual = unit
                .execute(adapter, &[c::Value::Str(input.as_str().into())], 1_000_000)
                .unwrap();
            let c::Value::Option { value, .. } = actual else {
                panic!()
            };
            assert_eq!(
                value.as_deref(),
                result
                    .as_ref()
                    .map(|v| match index {
                        0 => c::Value::UInt {
                            ty: c::UInt::U32,
                            value: v.as_u64().unwrap()
                        },
                        1 => c::Value::Bool(v.as_bool().unwrap()),
                        _ => c::Value::String(v.as_str().unwrap().into()),
                    })
                    .as_ref(),
                "{input:?}"
            );
            expected.push(json!([input, result.map(|value| json!({"value":value}))]));
        }
        node(&unit, expected);
    }
}

// Both fields of ParsedText are String. Equal types cannot justify taking
// the field that still backs the unconsumed suffix.
#[test]
#[ignore = "requires the original revised Charon artifact"]
fn partial_product_refusals() {
    let input: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    for (i, key, value) in [
        (
            12,
            "/Assign/1/Use/0/Move/kind/Projection/1/Field/1",
            json!(1),
        ),
        (12, "/Assign/1/Use/1", json!("No")),
        (
            14,
            "/Drop/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(26),
        ),
        (20, "/Assign/1/Use/0/Copy/0/kind/Local", json!(20)),
        (
            21,
            "/Call/on_unwind/statements/1/kind/Drop/fn_ptr/kind/Fun",
            json!(999999),
        ),
        (23, "/Assign/1/Aggregate/1/1/Move/kind/Local", json!(40)),
        (
            26,
            "/Drop/on_unwind/statements/1/kind/Drop/place/kind/Local",
            json!(16),
        ),
    ] {
        let mut document = input.clone();
        let mut rows = function_body(&mut document, &["todomvc", "json", "decode_task"]);
        for n in [9, 12, 21, 13, 21, 13, 20] {
            rows = rows[n]["kind"]["Switch"]["branches"][1]["statements"]
                .as_array_mut()
                .unwrap();
        }
        let slot = rows[i]["kind"].pointer_mut(key).unwrap();
        assert_ne!(*slot, value);
        *slot = value;
        let source: l::Source = serde_json::from_value(document).unwrap();
        assert!(lower(&source, "decode_task").is_err(), "accepted {i} {key}");
    }
}

#[test]
#[ignore = "requires the original revised Charon artifact"]
fn accumulator_refusals() {
    let input: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let valid: l::Source = serde_json::from_value(input.clone()).unwrap();
    let p = lower(&valid, "decode").unwrap();
    assert!(
        p.functions[0]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|i| matches!(
                i.operation,
                c::Operation::VectorAppendWithCapacityTrap { .. }
            ))
    );
    for (push, i, key, value) in [
        (
            false,
            11,
            "/Call/call/func/Regular/generics/types",
            json!([]),
        ),
        (false, 12, "/Borrowck/FakeRead/kind/Local", json!(20)),
        (false, 32, "/Drop/fn_ptr/kind/Fun", json!(999999)),
        (true, 11, "/Assign/1/Ref/kind", json!("Shared")),
        (true, 11, "/Assign/1/Ref/place/kind/Local", json!(70)),
        (
            true,
            13,
            "/Assign/1/Use/0/Move/kind/Projection/1/Field/1",
            json!(1),
        ),
        (true, 13, "/Assign/1/Use/1", json!("No")),
        (true, 14, "/Call/call/args/0/Move/kind/Local", json!(45)),
        (true, 14, "/Call/call/args/1/Move/kind/Local", json!(37)),
        (
            true,
            14,
            "/Call/call/func/Regular/generics/trait_refs",
            json!([]),
        ),
        (
            true,
            14,
            "/Call/on_unwind/statements/2/kind/Drop/place/kind/Local",
            json!(20),
        ),
        (
            true,
            14,
            "/Call/on_unwind/statements/2/kind/Drop/fn_ptr/kind/Fun",
            json!(999999),
        ),
        (true, 16, "/StorageDead", json!(43)),
        (
            true,
            23,
            "/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(0),
        ),
    ] {
        let mut document = input.clone();
        let mut rows = function_body(&mut document, &["todomvc", "json", "decode"]);
        for n in [9, 12, 21, 13, 21] {
            rows = rows[n]["kind"]["Switch"]["branches"][1]["statements"]
                .as_array_mut()
                .unwrap();
        }
        if push {
            rows=rows[30]["kind"]["Loop"]["statements"][2]["kind"]["Switch"]["branches"][0]["statements"][11]["kind"]["Switch"]["branches"][1]["statements"].as_array_mut().unwrap();
        }
        let slot = rows[i]["kind"].pointer_mut(key).unwrap();
        assert_ne!(*slot, value);
        *slot = value;
        let source: l::Source = serde_json::from_value(document).unwrap();
        assert!(lower(&source, "decode").is_err(), "accepted {i} {key}");
    }
}
