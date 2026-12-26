use super::*;
use crate::scalar_core::{fieldless_enums, optional_drops, owned_text, vectors};
use std::{fs, path::Path};

const AUTHORIZED: &[u8] = br#"{
    "imports":{"persist":["./fixture-host.mjs","persist"]},
    "host_signatures":{"persist":[["text","{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"],"unit"]}
}"#;

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn name(decl: &l::Declaration) -> Option<&str> {
    decl.item_meta.name.last().and_then(l::PathPart::ident)
}

fn verify(
    retained: &Value,
    bindings: &[u8],
    method: &str,
    host: &str,
    call: l::Id,
    alter: impl FnOnce(&mut ResolvedCapability),
) -> Result<Witness> {
    let source: l::Source = serde_json::from_value(retained.clone()).unwrap();
    let mut resolved = super::super::resolve(&source, bindings)?
        .into_iter()
        .find(|capability| capability.symbol == host)
        .unwrap();
    alter(&mut resolved);
    let caller = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| name(decl) == Some(method))
        .unwrap();
    let option = l::option_schema::identify(&source)?;
    let option_declaration = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| Some(d.def_id) == option);
    let records = RecordContext {
        option_declaration,
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        owned_text: owned_text::Intrinsics::identify(&source)?,
        enums: fieldless_enums::Enums::identify(&source),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    assert!(records.wire_records.is_empty());
    assert!(!records.wire_scope);
    check(&source, caller, call, &resolved, &records)
}

fn declaration(source: &mut Value, id: l::Id) -> &mut Value {
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|declaration| declaration["def_id"] == id)
        .unwrap()
}

fn fresh_statements(source: &mut Value) -> &mut Vec<Value> {
    declaration(source, 21)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn refuses(baseline: &Value, expected: &str, edit: impl FnOnce(&mut Vec<Value>)) {
    let mut changed = baseline.clone();
    edit(fresh_statements(&mut changed));
    assert_eq!(
        verify(&changed, AUTHORIZED, "save_fresh", "persist", 38, |_| {}).unwrap_err(),
        expected,
    );
}

#[test]
#[ignore = "requires the retained unchanged TodoMVC LLBC and approved DOM host table"]
fn actual_apply_passes_one_fresh_snapshot_to_original_write() {
    let input = read(std::env::var_os("LLBC_FRESH_RECORD_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_FRESH_RECORD_BINDINGS").unwrap()).unwrap();
    let observed = verify(&input, &bindings, "apply", "dom_write_json", 124, |_| {}).unwrap();
    assert_eq!(
        observed,
        Witness {
            host: 139,
            nominal: 25,
            owner: 9,
            producer: 126,
            producer_call: 113,
            loan: 8,
            forwarded: 7,
            borrow_statement: 115,
            reborrow_statement: 116,
            key: 5,
            call: 124,
            drop_glue: 197,
            normal_drop: 130,
            unwind_drop: 120,
            owner_end: 132,
        }
    );
}

#[test]
#[ignore = "requires fresh pinned Charon extractions of the owned host write fixture"]
fn fresh_nominal_write_observes_original_lifetimes_and_cleanup() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_FRESH_RECORD_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        let observed = verify(&input, AUTHORIZED, "save_fresh", "persist", 38, |_| {}).unwrap();
        assert_eq!(
            observed,
            Witness {
                host: 24,
                nominal: 7,
                owner: 7,
                producer: 20,
                producer_call: 29,
                loan: 6,
                forwarded: 5,
                borrow_statement: 31,
                reborrow_statement: 32,
                key: 3,
                call: 38,
                drop_glue: 28,
                normal_drop: 43,
                unwind_drop: 35,
                owner_end: 44,
            }
        );
        assert_eq!(
            verify(
                &input,
                AUTHORIZED,
                "save_fresh",
                "persist",
                38,
                |approved| {
                    approved.parameters[1]
                        .nominal_types
                        .remove(&observed.nominal);
                }
            )
            .unwrap_err(),
            "fresh host write requires its authorized readonly record capability"
        );
        assert_eq!(
            verify(
                &input,
                AUTHORIZED,
                "save_fresh",
                "persist",
                38,
                |approved| {
                    approved.parameters[1].borrowed = false;
                }
            )
            .unwrap_err(),
            "fresh host write requires its authorized readonly record capability"
        );
        assert_eq!(
            verify(
                &input,
                AUTHORIZED,
                "save_fresh",
                "persist",
                38,
                |approved| {
                    approved.parameters[1].contract = "{incorrect:u32}".into();
                }
            )
            .unwrap_err(),
            "fresh host write requires its authorized readonly record capability"
        );
        let absent_row_release = read(stage.join(format!("{target}-without-row-release.llbc")));
        assert_eq!(
            verify(
                &absent_row_release,
                AUTHORIZED,
                "save_fresh",
                "persist",
                38,
                |_| {}
            )
            .unwrap_err(),
            "wire release lacks a closed scalar element and no-custom-drop witness"
        );
        let custom_drop = read(stage.join(format!("{target}-custom-drop.llbc")));
        let custom_error = verify(
            &custom_drop,
            AUTHORIZED,
            "save_fresh",
            "persist",
            38,
            |_| {},
        )
        .unwrap_err();
        assert_eq!(custom_error, "unexpected generated wire drop locals");
        let escaped = "fresh host write local escapes or does not have a unique scope";
        refuses(&input, escaped, |s| {
            let owner = s[13]["kind"]["Assign"][1]["Ref"]["place"].clone();
            let mut other = s[22].clone();
            other["id"] = json!(6_000);
            other["kind"] = json!({"Borrowck":{"FakeRead":owner}});
            s.insert(22, other);
        });
        refuses(&input, escaped, |s| {
            let mut other = s[8].clone();
            other["id"] = json!(6_000);
            s.insert(9, other);
        });
        refuses(
            &input,
            "fresh host write local identity or type mismatch",
            |s| {
                s[13]["kind"]["Assign"][1]["Ref"]["place"]["kind"] = json!({"Global":{"id":6,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}});
            },
        );
        refuses(
            &input,
            "fresh host write requires the exact immutable loan assignment",
            |s| {
                s[13]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut");
            },
        );
        refuses(
            &input,
            "fresh host write requires the exact immutable loan assignment",
            |s| {
                s[14]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]["kind"]["Local"] =
                    json!(7_000);
            },
        );
        refuses(
            &input,
            "fresh host write requires canonical unit metadata",
            |s| {
                s[13]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"]["Untagged"]
                    ["Adt"]["id"] = json!(7_000);
            },
        );
        refuses(
            &input,
            "fresh host write call requires exact body region instantiation",
            |s| {
                s[15]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][1]["Body"] =
                    json!(7_000);
            },
        );
        refuses(
            &input,
            "fresh host write requires a by-value producer in a vacant local",
            |s| {
                s[11]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(24);
            },
        );
        refuses(
            &input,
            "fresh host write requires its original scoped owner and host call",
            |s| {
                s[16]["kind"]["StorageDead"] = json!(6);
            },
        );
        refuses(
            &input,
            "wire release requires exact generated drop instantiation",
            |s| {
                s[18]["kind"]["Drop"]["kind"] = json!("Precise");
            },
        );
        refuses(
            &input,
            "wire release requires exact generated drop instantiation",
            |s| {
                s[15]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]
                    ["Fun"] = json!(7_000);
            },
        );
        refuses(
            &input,
            "fresh host write release requires the original ordered unwind",
            |s| {
                s[15]["kind"]["Call"]["on_unwind"]["statements"][1]["kind"]["StorageDead"] =
                    json!(6_000);
            },
        );
        refuses(
            &input,
            "fresh host write cleanup termination mismatch",
            |s| {
                s[15]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]
                    ["statements"][1]["kind"]["UnwindTerminate"][1]["id"] = json!(7_000);
            },
        );
        refuses(
            &input,
            "fresh host write owner or loan survives its scoped normal drop",
            |s| {
                let mut marker = s.remove(19);
                marker["id"] = json!(6_000);
                s.insert(23, marker);
            },
        );
    }
}

#[test]
#[ignore = "requires the pinned host and wasm32 fresh host-record extractions"]
fn compiled_owned_snapshot_call() {
    use core_ir::{
        ExecutionError, FunctionId, Host, HostCapability, HostFailure, Type, UInt, Value,
    };

    struct Save(Vec<u32>);

    fn u32_value(value: u32) -> Value {
        Value::UInt {
            ty: UInt::U32,
            value: u64::from(value),
        }
    }

    impl Host for Save {
        fn call(
            &mut self,
            capability: &HostCapability,
            args: &[Value],
        ) -> std::result::Result<Value, HostFailure> {
            let [Value::Str(key), Value::Record(record)] = args else {
                panic!("host receives a key and an owned record");
            };
            assert_eq!(capability.name, "persist");
            assert_eq!(key.as_ref(), "fixture");
            let [
                version,
                Value::UInt {
                    ty: UInt::U32,
                    value,
                },
                Value::Vector { elements, .. },
            ] = record.fields()
            else {
                panic!("unexpected snapshot values");
            };
            assert_eq!(*version, u32_value(1));
            assert!(elements.is_empty());
            let value = u32::try_from(*value).unwrap();
            self.0.push(value);
            if value == 14 {
                return Err(HostFailure {
                    message: "original persistence failure".into(),
                });
            }
            Ok(Value::Unit)
        }
    }

    let manifest = br#"{
        "roots":["save_fresh"],"exports":[{"name":"save_fresh","function":0}],
        "boundary":"checked_rust_scalars"
    }"#;
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_FRESH_RECORD_FIXTURE").unwrap());
    for profile in ["host", "wasm32"] {
        let input = fs::read(stage.join(format!("{profile}.llbc"))).unwrap();
        let (unit, targets) =
            crate::compilation::compile_hosted_llbc_wire(&input, manifest, AUTHORIZED).unwrap();
        let [mapping] = targets.owned_imports.as_slice() else {
            panic!("expected the exact opted-in owned host mapping");
        };
        assert!(targets.imports.is_empty() && targets.wire_imports.is_empty());
        let [capability] = unit.host_capabilities() else {
            panic!("expected one host capability")
        };
        assert!(matches!(
            capability.parameters.as_slice(),
            [Type::Str, Type::Record(_)]
        ));
        let mut host = Save(Vec::new());
        for next in [0, 9, u32::MAX, 14] {
            let result = unit.execute_with_host(
                FunctionId(0),
                &[u32_value(next)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            if next == 14 {
                assert_eq!(
                    result,
                    Err(ExecutionError::HostFailure {
                        capability: mapping.capability,
                        error: HostFailure {
                            message: "original persistence failure".into()
                        },
                    })
                );
            } else {
                assert_eq!(result, Ok(Value::Unit));
            }
        }
        assert_eq!(host.0, [0, 9, u32::MAX, 14]);
    }
}

#[test]
#[ignore = "requires pinned Charon extractions of the readonly save arm"]
fn compiled_readonly_save_arm() {
    use core_ir::{
        ExecutionError, FunctionId, Host, HostCapability, HostFailure, Type, UInt, Value,
    };

    fn u32_value(value: u32) -> Value {
        Value::UInt {
            ty: UInt::U32,
            value: u64::from(value),
        }
    }

    struct Browser {
        fail: bool,
        writes: usize,
    }
    impl Host for Browser {
        fn call(
            &mut self,
            capability: &HostCapability,
            args: &[Value],
        ) -> std::result::Result<Value, HostFailure> {
            match (capability.name.as_str(), args) {
                ("open_saved", [Value::Str(key)]) => {
                    assert_eq!(key.as_ref(), "read-count");
                    let Type::OptionalWireRecord(record) = capability.result else {
                        panic!("wire shape")
                    };
                    Ok(Value::OptionalWireRecord {
                        record,
                        token: None,
                    })
                }
                ("persist", [Value::Str(key), Value::Record(snapshot)]) => {
                    assert_eq!(key.as_ref(), "fixture");
                    let [version, next_id, Value::Vector { elements, .. }] = snapshot.fields()
                    else {
                        panic!("snapshot shape")
                    };
                    assert_eq!(*version, u32_value(1));
                    assert_eq!(*next_id, u32_value(92));
                    assert!(elements.is_empty());
                    self.writes += 1;
                    if self.fail {
                        return Err(HostFailure {
                            message: "persistence".into(),
                        });
                    }
                    Ok(Value::Unit)
                }
                _ => panic!("unexpected save effect"),
            }
        }
    }

    let mut bindings: serde_json::Value = serde_json::from_slice(AUTHORIZED).unwrap();
    bindings["imports"]["open_saved"] = json!(["./fixture-host.mjs", "open_saved"]);
    bindings["host_signatures"]["open_saved"] = json!([["text"], "?{value:u32}"]);
    let bindings = serde_json::to_vec(&bindings).unwrap();
    let manifest = br#"{
        "roots":["save_readonly_if"],"exports":[{"name":"save_readonly_if","function":0}],
        "boundary":"checked_rust_scalars"
    }"#;
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_SAVE_ARM_FIXTURE").unwrap());
    for profile in ["host", "wasm32"] {
        let input = fs::read(stage.join(format!("save-{profile}.llbc"))).unwrap();
        let (unit, targets) =
            crate::compilation::compile_hosted_llbc_wire(&input, manifest, &bindings).unwrap();
        let [consumer] = targets.owned_imports.as_slice() else {
            panic!("one checked host consumer")
        };
        for (enabled, fail) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut kernel_host = Browser { fail, writes: 0 };
            let outcome = unit.execute_with_host(
                FunctionId(0),
                &[u32_value(u32::from(enabled))],
                300,
                &mut unit.record_storage(),
                &mut kernel_host,
            );
            assert_eq!(kernel_host.writes, usize::from(enabled));
            if enabled && fail {
                assert_eq!(
                    outcome,
                    Err(ExecutionError::HostFailure {
                        capability: consumer.capability,
                        error: HostFailure {
                            message: "persistence".into()
                        },
                    })
                );
            } else {
                assert_eq!(outcome, Ok(u32_value(92)));
            }
        }
    }
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC and its generated checked DOM bindings"]
fn actual_persist_authorization_selects_the_exact_live_snapshot_producer() {
    let input = read(std::env::var_os("LLBC_FRESH_RECORD_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_FRESH_RECORD_BINDINGS").unwrap()).unwrap();
    let handoff = verify(&input, &bindings, "apply", "dom_write_json", 124, |_| {}).unwrap();
    let source: l::Source = serde_json::from_value(input).unwrap();
    let producer = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.def_id == handoff.producer)
        .unwrap();
    let snapshot = vectors::bounded_map::live_snapshot::certify(&source, producer).unwrap();
    assert_eq!(snapshot.roles().snapshot, handoff.nominal);
    assert_eq!(snapshot.declaration().def_id, 126);
    assert_eq!(
        (handoff.producer_call, handoff.host, handoff.call),
        (113, 139, 124)
    );
    assert_eq!((handoff.normal_drop, handoff.unwind_drop), (130, 120));
}
