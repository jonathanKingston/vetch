//! Actual extracted excerpts, with deliberately mutated negative fixtures.
use llbc_emit_js::{compilation, llbc, llbc_storage_plan as p};
use serde_json::{Value, json};
fn fixture(name: &str) -> Value {
    serde_json::from_str(match name {
        "counter" => include_str!("fixtures/storage-plan/counter.json"),
        _ => include_str!("fixtures/storage-plan/reference-storage.json"),
    })
    .unwrap()
}
fn analyze(v: &Value, root: usize) -> Result<p::StoragePlan, String> {
    let s: llbc::Source = serde_json::from_value(v.clone()).unwrap();
    p::analyze(&s, &[root])
}
fn function(v: &mut Value, id: usize) -> &mut Value {
    v["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|f| f["def_id"] == id)
        .unwrap()
}
fn statements(v: &mut Value, id: usize) -> &mut Vec<Value> {
    function(v, id)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}
fn borrow(v: &mut Value, id: usize) -> &mut Value {
    statements(v, id)
        .iter_mut()
        .find_map(|s| {
            s.get_mut("kind")?
                .get_mut("Assign")?
                .get_mut(1)?
                .get_mut("Ref")
        })
        .unwrap()
}
#[test]
fn recorded_local_records_and_inherent_method_are_planned_by_identity() {
    for (name, root, local, count) in [("reference", 22, 2, 2), ("counter", 21, 3, 3)] {
        let plan = analyze(&fixture(name), root).unwrap();
        assert_eq!(plan.functions.len(), count);
        let root = plan
            .functions
            .iter()
            .find(|f| f.declaration == root)
            .unwrap();
        assert_eq!(
            root.storage_locals.iter().copied().collect::<Vec<_>>(),
            vec![local]
        );
        assert!(root.borrows.iter().any(|b| b.two_phase));
    }
}
#[test]
fn metadata_is_retained_but_new_strictness_is_planner_only() {
    for mode in 0..8 {
        let mut v = fixture("reference");
        let b = borrow(&mut v, 22);
        match mode {
            0 => {
                b.as_object_mut().unwrap().remove("ptr_metadata");
            }
            1 => b["ptr_metadata"] = Value::Null,
            2 => b["ptr_metadata"] = json!({"Move":{}}),
            3 => b["ptr_metadata"]["Const"]["Untagged"]["kind"] = json!({"Adt":[null,[1]]}),
            4 => b["ptr_metadata"]["Const"]["Untagged"]["kind"] = json!({"Adt":[3,[]]}),
            5 => {
                b["ptr_metadata"]["Const"]["Untagged"]["ty"] = json!({"Untagged":{"Scalar":"Bool"}})
            }
            6 => b["kind"] = json!("Shared"),
            _ => b["place"]["ty"] = json!({"Untagged":{"Scalar":"Bool"}}),
        }
        assert!(serde_json::from_value::<llbc::Source>(v.clone()).is_ok());
        assert!(analyze(&v, 22).is_err(), "mutation {mode}");
    }
}
#[test]
fn abi_regions_safety_and_private_signatures_fail_closed() {
    for mode in 0..9 {
        let mut v = fixture("counter");
        match mode {
            0 => {
                function(&mut v, 27)["signature"]
                    .as_object_mut()
                    .unwrap()
                    .remove("abi");
            }
            1 => function(&mut v, 27)["signature"]["is_unsafe"] = json!(true),
            2 => function(&mut v, 27)["signature"]["abi"] = json!("C"),
            3 => {
                function(&mut v, 27)["signature"]["inputs"][0]["Untagged"]["Ref"][0] =
                    json!({"Unknown":0})
            }
            4 => function(&mut v, 27)["generics"]["types"] = json!([{}]),
            5 => {
                let s = statements(&mut v, 21)
                    .iter_mut()
                    .find(|s| s["kind"].get("Call").is_some())
                    .unwrap();
                s["kind"]["Call"]["call"]
                    .as_object_mut()
                    .unwrap()
                    .remove("safety");
            }
            6 => {
                function(&mut v, 27)["src"]["InherentImpl"]["self_ty"]["Untagged"]["Adt"]["id"] =
                    json!(99)
            }
            7 => {
                let s = statements(&mut v, 21)
                    .iter_mut()
                    .find(|s| s["kind"].get("Call").is_some())
                    .unwrap();
                s["kind"]["Call"]["call"]["args"]
                    .as_array_mut()
                    .unwrap()
                    .pop();
            }
            _ => {
                function(&mut v, 27)["signature"]["inputs"][0]["Untagged"]["Ref"][2] =
                    json!("Shared")
            }
        }
        assert!(analyze(&v, 21).is_err(), "mutation {mode}");
    }
}
#[test]
fn public_reference_roots_and_non_immediate_reservations_refuse() {
    assert!(
        analyze(&fixture("reference"), 20)
            .unwrap_err()
            .contains("public")
    );
    let mut v = fixture("counter");
    let seq = statements(&mut v, 21);
    let index = seq
        .iter()
        .position(|s| s["kind"]["Assign"][1].get("Ref").is_some())
        .unwrap();
    let call = seq
        .iter()
        .find(|s| s["kind"].get("Call").is_some())
        .unwrap()
        .clone();
    seq.insert(index + 1, call);
    assert!(analyze(&v, 21).is_err());
}
#[test]
fn planning_does_not_enable_existing_compiler_admission() {
    let v = fixture("counter");
    assert!(analyze(&v, 21).is_ok());
    let manifest=br#"{"roots":["update_mut"],"exports":[{"name":"update_mut","function":0}],"boundary":"checked_rust_scalars"}"#;
    assert!(compilation::compile("llbc", &serde_json::to_vec(&v).unwrap(), manifest).is_err());
}
#[test]
fn dead_moved_uninitialized_and_nonlocal_call_destinations_refuse() {
    for mode in 0..6 {
        let mut v = fixture("reference");
        let seq = statements(&mut v, 22);
        let call = seq
            .iter()
            .position(|s| s["kind"].get("Call").is_some())
            .unwrap();
        let aggregate = seq
            .iter()
            .position(|s| s["kind"]["Assign"][1].get("Aggregate").is_some())
            .unwrap();
        match mode {
            0 => {
                seq.remove(aggregate);
            }
            1 => {
                seq.insert(aggregate, json!({"kind":{"StorageDead":3}}));
            }
            2 => {
                let old = seq[call].clone();
                seq.insert(call + 1, old);
            }
            3 => {
                seq.insert(call, json!({"kind":{"StorageDead":5}}));
            }
            4 => {
                let read = seq
                    .iter()
                    .find(|s| s["kind"]["Assign"][0]["kind"]["Local"] == 0)
                    .unwrap()
                    .clone();
                seq.insert(call, read);
            }
            _ => {
                let destination = seq
                    .iter()
                    .find_map(|s| {
                        s["kind"]["Assign"][1]["Use"][0]["Copy"][0]
                            .as_object()
                            .map(|o| Value::Object(o.clone()))
                    })
                    .unwrap();
                seq[call]["kind"]["Call"]["dest"] = destination;
            }
        }
        assert!(analyze(&v, 22).is_err(), "state mutation {mode}");
    }
    let mut v = fixture("counter");
    statements(&mut v, 27).insert(0, json!({"kind":{"StorageDead":1}}));
    assert!(analyze(&v, 21).unwrap_err().contains("uninitialized"));
}
#[test]
fn sparse_archived_excerpts_are_reference_inputs_only() {
    let directory = std::env::temp_dir().join(format!("llbc-storage-plan-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let bindings = directory.join("bindings.json");
    std::fs::write(
        &bindings,
        br#"{"owned_collections":true,"readable_locals":true,"export_only":["local_call"]}"#,
    )
    .unwrap();
    let mut source = fixture("reference");
    for mode in 0..2 {
        if mode == 1 {
            fn discard(v: &mut Value) {
                match v {
                    Value::Object(o) => {
                        for k in ["ptr_metadata", "is_unsafe", "abi", "safety"] {
                            o.remove(k);
                        }
                        if let Some(a) = o.get_mut("Ref").and_then(Value::as_array_mut) {
                            a[0] = Value::Null;
                        }
                        for child in o.values_mut() {
                            discard(child);
                        }
                    }
                    Value::Array(a) => {
                        for child in a {
                            discard(child);
                        }
                    }
                    _ => {}
                }
            }
            discard(&mut source);
        }
        let input = directory.join(format!("input{mode}.llbc"));
        let output = directory.join(format!("output{mode}.mjs"));
        std::fs::write(&input, serde_json::to_vec(&source).unwrap()).unwrap();
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_llbc-emit-js"))
            .args([&input, &output, &bindings])
            .output()
            .unwrap();
        // The archived excerpt deliberately omits unrelated declarations.
        // It is not an admissible full shared compilation unit.
        assert_eq!(result.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("inconsistent LLBC function identity")
        );
        assert!(!output.exists() && !output.with_extension("d.mts").exists());
        #[cfg(feature = "legacy-reference")]
        {
            let reference =
                std::process::Command::new(env!("CARGO_BIN_EXE_llbc-emit-js-legacy-reference"))
                    .args([&input, &output, &bindings])
                    .output()
                    .unwrap();
            assert!(
                reference.status.success(),
                "{}",
                String::from_utf8_lossy(&reference.stderr)
            );
            assert_eq!(
                std::fs::read_to_string(output).unwrap(),
                include_str!("fixtures/storage-plan/local_call.expected.mjs")
            );
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn straight_line_body_requires_an_initialized_return() {
    let mut v = fixture("reference");
    statements(&mut v, 22).retain(|s| s["kind"] != "Return");
    assert!(analyze(&v, 22).unwrap_err().contains("requires return"));
}
