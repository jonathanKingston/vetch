//! Synthetic LLBC schemas; the adjacent Rust fixture is not yet extracted here.
use core_ir::{FunctionId, UInt, Value};
use llbc_emit_js::{compilation, declarations};
use serde_json::{Value as Json, json};

fn ty(width: &str) -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}
fn place(id: usize, width: &str) -> Json {
    json!({"kind":{"Local":id},"ty":ty(width)})
}
fn copy(id: usize, width: &str) -> Json {
    json!({"Copy":[place(id,width),null]})
}
fn literal(width: &str, text: &str) -> Json {
    json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":[width,text]}},"ty":ty(width)}}})
}
fn statement(kind: Json) -> Json {
    json!({"kind":kind})
}
fn fixture(bytes: u8) -> Json {
    // Derivative of the existing frozen handbuilt u32 schema; all values fit u8.
    let text = include_str!("fixtures/switches/u32.llbc").replace("\"U32\"", "\"U8\"");
    let mut source: Json = serde_json::from_str(&text).unwrap();
    source["translated"]["target_information"] =
        json!([{"key":"synthetic-profile","value":{"target_pointer_size":bytes}}]);
    let tags = switch(&mut source)["data"]["branches"]
        .as_array_mut()
        .unwrap();
    tags[0][0]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = json!("0");
    tags[1][0]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = json!("255");
    tags[1][1] = json!(0); // grouped boundary tags, plus an independent default.
    source
}
fn statements(s: &mut Json) -> &mut Vec<Json> {
    s["translated"]["fun_decls"][0]["Ok"]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}
fn switch(s: &mut Json) -> &mut Json {
    &mut statements(s)[0]["kind"]["Switch"]
}
fn compile(s: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile(
        "llbc",
        &serde_json::to_vec(s).unwrap(),
        include_bytes!("fixtures/switches/manifest.json"),
    )
}
fn byte(value: u8) -> Value {
    Value::UInt {
        ty: UInt::U8,
        value: value.into(),
    }
}
fn looped(mut s: Json) -> Json {
    let body = std::mem::take(statements(&mut s));
    *statements(&mut s) = vec![statement(json!({"Loop":{"statements":body}}))];
    s
}
fn dead(mut s: Json, bytes: u8) -> Json {
    let prefix = statements(&mut fixture(bytes))[0].clone();
    statements(&mut s).insert(0, prefix);
    s
}
#[test]
fn u8_boundary_grouped_default_and_returning_arms_use_both_profiles_and_paths() {
    for bytes in [4, 8] {
        let s = fixture(bytes);
        for input in [s.clone(), looped(s)] {
            let unit = compile(&input).unwrap();
            backend_js::lower_unit(&unit).unwrap();
            assert_eq!(
                declarations::emit(&unit).unwrap(),
                "export function run(p0: number, p1: boolean): number;\n"
            );
            for n in 0..=u8::MAX {
                let expected = if n == 0 || n == 255 { 10 } else { 20 };
                assert_eq!(
                    unit.execute(FunctionId(0), &[byte(n), Value::Bool(false)], 100),
                    Ok(byte(expected))
                );
            }
        }
        let mut only_default = fixture(bytes);
        let s = switch(&mut only_default);
        s["data"]["branches"] = json!([]);
        s["data"]["fallback"] = json!(0);
        s["branches"].as_array_mut().unwrap().pop();
        assert_eq!(
            compile(&only_default).unwrap().execute(
                FunctionId(0),
                &[byte(255), Value::Bool(true)],
                100
            ),
            Ok(byte(10))
        );
    }
}
#[test]
fn malformed_u8_tags_subjects_and_arms_refuse_in_original_live_dead_and_cfg_source() {
    for bytes in [4, 8] {
        for case in 0..14 {
            let mut s = fixture(bytes);
            let sw = switch(&mut s);
            let expected = match case {
                0 => {
                    sw["data"]["branches"][1][0] = sw["data"]["branches"][0][0].clone();
                    "duplicate u8 switch tag"
                }
                1 => {
                    sw["data"]["fallback"] = Json::Null;
                    "u8 switch requires fallback"
                }
                2 => {
                    sw["data"]["branches"][0][1] = json!(999);
                    "unknown or unselected u8 switch branch"
                }
                3 => {
                    sw["branches"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"statements":[]}));
                    "unknown or unselected u8 switch branch"
                }
                4 => {
                    sw["data"]["branches"][0][0]["Untagged"]["kind"]["Integer"]["Unsigned"][0] =
                        json!("U32");
                    "mistyped u8 switch tag"
                }
                5 => {
                    sw["data"]["branches"][0][0]["Untagged"]["ty"] = ty("U32");
                    "mistyped u8 switch tag"
                }
                6..=8 => {
                    sw["data"]["branches"][0][0]["Untagged"]["kind"]["Integer"]["Unsigned"][1] =
                        json!(["256", "-1", "1.5"][case - 6]);
                    "invalid u8 switch tag"
                }
                9 => {
                    sw["data"]["branches"][0][0]["Untagged"]["kind"] = json!({"Bool":true});
                    "u8 switch requires unsigned tags"
                }
                10 => {
                    sw["data"]["scrutinee"]["Value"]["Copy"][0]["kind"]["Local"] = json!(99);
                    "LLBC place type mismatch"
                }
                11 => {
                    sw["data"]["scrutinee"]["Value"]["Copy"][0]["ty"] = ty("U32");
                    "LLBC place type mismatch"
                }
                12 => {
                    sw["data"]["fallback"] = json!(999);
                    "unknown or unselected u8 switch branch"
                }
                _ => {
                    sw["data"]["scrutinee"] = json!({"Discriminant":place(1,"U8")});
                    "scalar Core refuses discriminant switch"
                }
            };
            for input in [s.clone(), dead(s, bytes)] {
                assert_eq!(compile(&input).unwrap_err(), expected);
                assert_eq!(compile(&looped(input)).unwrap_err(), expected);
            }
        }
    }
}
#[test]
fn u8_dead_valid_switches_emit_no_work_and_live_initializedness_is_preserved() {
    for bytes in [4, 8] {
        let base = fixture(bytes);
        let extra = dead(base.clone(), bytes);
        assert_eq!(
            backend_js::lower_unit(&compile(&base).unwrap())
                .unwrap()
                .source(),
            backend_js::lower_unit(&compile(&extra).unwrap())
                .unwrap()
                .source()
        );
        let mut killed = base;
        statements(&mut killed).insert(0, statement(json!({"StorageDead":1})));
        assert!(
            compile(&killed)
                .unwrap_err()
                .contains("uninitialized record/scalar local")
        );
    }
}
#[test]
fn u8_switches_in_loops_transfer_changed_local_state_without_u8_arithmetic() {
    for bytes in [4, 8] {
        let mut source = fixture(bytes);
        let f = &mut source["translated"]["fun_decls"][0]["Ok"];
        f["signature"]["inputs"][1] = ty("U32");
        f["body"]["Structured"]["locals"]["locals"][2]["ty"] = ty("U32");
        f["body"]["Structured"]["locals"]["locals"]
            .as_array_mut()
            .unwrap()
            .push(json!({"index":3,"name":null,"ty":{"Untagged":{"Scalar":"Bool"}}}));
        let mut dispatch = switch(&mut source).clone();
        dispatch["data"]["scrutinee"] = json!({"Value":copy(0,"U8")});
        dispatch["branches"] = json!([{"statements":[statement(json!({"Assign":[place(0,"U8"),{"Use":[literal("U8","1"),null]}]}))]},{"statements":[statement(json!({"Assign":[place(0,"U8"),{"Use":[literal("U8","0"),null]}]}))]}]);
        let active = vec![
            statement(json!({"Switch":dispatch})),
            statement(
                json!({"Assign":[place(2,"U32"),{"BinaryOp":[{"Sub":"Panic"},copy(2,"U32"),literal("U32","1")]}]}),
            ),
            statement(json!({"Continue":0})),
        ];
        *statements(&mut source) = vec![
            statement(json!({"Assign":[place(0,"U8"),{"Use":[copy(1,"U8"),null]}]})),
            statement(
                json!({"Loop":{"statements":[statement(json!({"Assign":[{"kind":{"Local":3},"ty":{"Untagged":{"Scalar":"Bool"}}},{"BinaryOp":["Gt",copy(2,"U32"),literal("U32","0")]}]})),statement(json!({"Switch":{"data":{"scrutinee":{"Value":{"Copy":[{"kind":{"Local":3},"ty":{"Untagged":{"Scalar":"Bool"}}},null]}},"branches":[[{"Untagged":{"kind":{"Bool":false},"ty":{"Untagged":{"Scalar":"Bool"}}}},0]],"fallback":1},"branches":[{"statements":[statement(json!({"Break":0}))]},{"statements":active}]}}))]}}),
            ),
            statement(json!("Return")),
        ];
        let unit = compile(&source).unwrap();
        backend_js::lower_unit(&unit).unwrap();
        for n in [0, 1, 7, 254, 255] {
            for count in [0u32, 1, 2, 7] {
                let mut expected = n;
                for _ in 0..count {
                    expected = if expected == 0 || expected == 255 {
                        1
                    } else {
                        0
                    };
                }
                assert_eq!(
                    unit.execute(
                        FunctionId(0),
                        &[
                            byte(n),
                            Value::UInt {
                                ty: UInt::U32,
                                value: count.into()
                            }
                        ],
                        1000
                    ),
                    Ok(byte(expected))
                );
            }
        }
    }
}
