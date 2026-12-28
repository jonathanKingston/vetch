//! Handbuilt LLBC admission controls, not extracted Rust or preservation proofs.
use core_ir::{FunctionId, UInt, Value};
use llbc_emit_js::{compilation, declarations};
use serde_json::{Value as Json, json};
fn fixture(kind: &str) -> Json {
    let mut source: Json = serde_json::from_str(match kind {
        "u32" => include_str!("fixtures/switches/u32.llbc"),
        "bool" => include_str!("fixtures/switches/bool.llbc"),
        _ => unreachable!(),
    })
    .unwrap();
    // Historical handbuilt schema fixtures predate mandatory target metadata.
    // Preserve the frozen inputs while making this synthetic profile explicit.
    source["translated"]["target_information"] =
        json!([{"key":"synthetic64","value":{"target_pointer_size":8}}]);
    source
}
fn statements(source: &mut Json) -> &mut Vec<Json> {
    source["translated"]["fun_decls"][0]["Ok"]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}
fn switch(source: &mut Json) -> &mut Json {
    &mut statements(source)[0]["kind"]["Switch"]
}
fn dead(mut source: Json) -> Json {
    let prefix = statements(&mut fixture("bool"))[0].clone();
    statements(&mut source).insert(0, prefix);
    source
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile(
        "llbc",
        &serde_json::to_vec(source).unwrap(),
        include_bytes!("fixtures/switches/manifest.json"),
    )
}
fn looped(mut source: Json) -> Json {
    let body = std::mem::take(statements(&mut source));
    *statements(&mut source) = vec![json!({"kind":{"Loop":{"statements":body}}})];
    source
}
fn assert_pair(source: Json, expected: &str) {
    for input in [source.clone(), dead(source)] {
        assert_eq!(compile(&input).unwrap_err(), expected, "CPS source");
        assert_eq!(compile(&looped(input)).unwrap_err(), expected, "CFG source");
    }
}
fn uint(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
#[test]
fn live_and_dead_u32_switches_share_all_subject_and_schema_checks() {
    for case in 0..10 {
        let mut source = fixture("u32");
        let s = switch(&mut source);
        let expected = match case {
            0 => {
                s["data"]["branches"][1][0] = s["data"]["branches"][0][0].clone();
                "duplicate u32 switch tag"
            }
            1 => {
                s["data"]["fallback"] = Json::Null;
                "u32 switch requires fallback"
            }
            2 => {
                s["data"]["branches"][0][1] = json!(999);
                "unknown or unselected u32 switch branch"
            }
            3 => {
                s["data"]["branches"][0][0]["Untagged"]["ty"] =
                    json!({"Untagged":{"Scalar":"Bool"}});
                "mistyped u32 switch tag"
            }
            4 => {
                s["data"]["scrutinee"]["Value"]["Copy"][0]["kind"]["Local"] = json!(99);
                "LLBC place type mismatch"
            }
            5 => {
                s["data"]["branches"][0][0]["Untagged"]["kind"]["Integer"]["Unsigned"][1] =
                    json!("4294967296");
                "invalid u32 switch tag"
            }
            6 => {
                s["data"]["fallback"] = json!(999);
                "unknown or unselected u32 switch branch"
            }
            7 => {
                let extra = s["branches"][0].clone();
                s["branches"].as_array_mut().unwrap().push(extra);
                "unknown or unselected u32 switch branch"
            }
            8 => {
                s["data"]["scrutinee"] = json!({"Discriminant":{"kind":{"Local":1},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}}});
                "scalar Core refuses discriminant switch"
            }
            _ => {
                s["data"]["branches"][0][0]["Untagged"]["kind"] = json!({"Bool":true});
                "u32 switch requires unsigned tags"
            }
        };
        assert_pair(source, expected);
    }
}
#[test]
fn live_and_dead_bool_switches_share_tag_arm_and_subject_checks() {
    for case in 0..10 {
        let mut source = fixture("bool");
        let s = switch(&mut source);
        let expected = match case {
            0 => {
                s["data"]["branches"][1][0] = s["data"]["branches"][0][0].clone();
                "duplicate/mistyped bool tag"
            }
            1 => {
                s["data"]["branches"][0][0]["Untagged"]["ty"] =
                    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
                "duplicate/mistyped bool tag"
            }
            2 => {
                s["data"]["branches"][0][0]["Untagged"]["kind"] =
                    json!({"Integer":{"Unsigned":["U32","7"]}});
                "scalar Core requires bool tags"
            }
            3 => {
                s["data"]["branches"].as_array_mut().unwrap().pop();
                s["data"]["fallback"] = Json::Null;
                "missing bool arm"
            }
            4 => {
                s["data"]["branches"][0][1] = json!(999);
                "unknown bool branch"
            }
            5 => {
                let extra = s["branches"][0].clone();
                s["branches"].as_array_mut().unwrap().push(extra);
                "unselected LLBC branch"
            }
            6 => {
                s["data"]["scrutinee"] = json!({"Discriminant":{"kind":{"Local":2},"ty":{"Untagged":{"Scalar":"Bool"}}}});
                "scalar Core refuses discriminant switch"
            }
            7 => {
                s["data"]["scrutinee"]["Value"]["Copy"][0]["kind"]["Local"] = json!(99);
                "LLBC place type mismatch"
            }
            8 => {
                s["data"]["branches"].as_array_mut().unwrap().pop();
                s["data"]["fallback"] = json!(999);
                "unknown bool branch"
            }
            _ => {
                // A malformed unused fallback is still invalid source metadata.
                // Both explicit tags remain present in this control.
                s["data"]["fallback"] = json!(999);
                "unknown bool branch"
            }
        };
        assert_pair(source, expected);
    }
}
#[test]
fn unsupported_subject_type_refuses_without_initializing_the_live_environment() {
    let mut source = fixture("u32");
    let unit = json!({"Untagged":{"Adt":{"id":0,"builtin":"Tuple","generics":{}}}});
    source["translated"]["fun_decls"][0]["Ok"]["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap()
        .push(json!({"index":3,"name":null,"ty":unit}));
    switch(&mut source)["data"]["scrutinee"] =
        json!({"Value":{"Move":{"kind":{"Local":3},"ty":unit}}});
    assert_pair(source, "scalar Core requires Boolean/u8/u32 switch");
    for killed in [false, true] {
        let mut source = fixture("u32");
        if killed {
            statements(&mut source).insert(0, json!({"kind":{"StorageDead":1}}));
        } else {
            switch(&mut source)["data"]["scrutinee"]["Value"]["Copy"][0]["kind"]["Local"] =
                json!(0);
        }
        assert!(
            compile(&source)
                .unwrap_err()
                .contains("uninitialized record/scalar local")
        );
    }
}
#[test]
fn valid_live_outputs_match_captured_pre_fix_bytes_and_core_results() {
    for kind in ["u32", "bool"] {
        let unit = compile(&fixture(kind)).unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        let expected = match kind {
            "u32" => include_str!("fixtures/switches/u32.mjs"),
            _ => include_str!("fixtures/switches/bool.mjs"),
        };
        assert_eq!(module.source(), expected);
        assert_eq!(
            declarations::emit(&unit).unwrap(),
            include_str!("fixtures/switches/expected.d.mts")
        );
        for n in [0, 7, 8, u32::MAX as u64] {
            for flag in [false, true] {
                let expected = if kind == "u32" {
                    if n == 7 { 10 } else { 20 }
                } else if flag {
                    10
                } else {
                    20
                };
                assert_eq!(
                    unit.execute(FunctionId(0), &[uint(n), Value::Bool(flag)], 100),
                    Ok(uint(expected))
                );
            }
        }
    }
}
#[test]
fn valid_dead_switches_do_not_emit_work_or_perturb_live_values() {
    for kind in ["u32", "bool"] {
        let with_dead = dead(fixture(kind));
        let mut without_dead = with_dead.clone();
        statements(&mut without_dead).pop();
        let source = |input: &Json| {
            backend_js::lower_unit(&compile(input).unwrap())
                .unwrap()
                .source()
                .to_string()
        };
        assert_eq!(source(&with_dead), source(&without_dead));
    }
    let mut grouped = fixture("u32");
    let s = switch(&mut grouped);
    s["data"]["branches"][1][1] = json!(0);
    assert!(compile(&grouped).is_ok());
    let mut fallback = fixture("u32");
    let s = switch(&mut fallback);
    s["data"]["branches"] = json!([]);
    s["data"]["fallback"] = json!(0);
    s["branches"].as_array_mut().unwrap().pop();
    let unit = compile(&fallback).unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[uint(42), Value::Bool(false)], 100),
        Ok(uint(10))
    );
}
#[test]
fn original_structural_refusals_still_precede_switch_schema_errors() {
    let mut source = fixture("u32");
    let s = switch(&mut source);
    s["data"]["fallback"] = Json::Null;
    s["branches"][0]["statements"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":{"StorageDead":99}}));
    s["branches"][0]["statements"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"Return"}));
    assert_pair(source, "statement after LLBC return");
}

#[test]
fn cfg_and_cps_share_switch_results_and_live_initialization() {
    for kind in ["u32", "bool"] {
        let source = fixture(kind);
        let cps = compile(&source).unwrap();
        let cfg = compile(&looped(source)).unwrap();
        for n in [0, 7, 8, u64::from(u32::MAX)] {
            for flag in [false, true] {
                let args = [uint(n), Value::Bool(flag)];
                assert_eq!(
                    cfg.execute(FunctionId(0), &args, 100),
                    cps.execute(FunctionId(0), &args, 100)
                );
            }
        }
        let mut killed = fixture(kind);
        statements(&mut killed).insert(0, json!({"kind":{"StorageDead":1}}));
        if kind == "bool" {
            statements(&mut killed)[0] = json!({"kind":{"StorageDead":2}});
        }
        assert!(
            compile(&looped(killed))
                .unwrap_err()
                .contains("uninitialized record/scalar local")
        );
    }
}
