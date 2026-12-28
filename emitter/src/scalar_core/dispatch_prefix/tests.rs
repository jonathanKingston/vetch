use super::*;
use std::{fs, path::PathBuf};

fn decode(data: &Value, name: &str) -> Result<Prefix> {
    let source: l::Source = serde_json::from_value(data.clone()).unwrap();
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap();
    check(&source, root)
}

fn input(path: impl Into<PathBuf>) -> Value {
    serde_json::from_slice(&fs::read(path.into()).unwrap()).unwrap()
}

fn function<'a>(data: &'a mut Value, name: &str) -> &'a mut Value {
    data["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| {
            d["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .and_then(|p| p["Ident"][0].as_str())
                == Some(name)
        })
        .unwrap()
}

fn body<'a>(data: &'a mut Value, name: &str) -> &'a mut Vec<Value> {
    function(data, name)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn recv(data: &mut Value) -> &mut Vec<Value> {
    body(data, "receive")
}

fn refuse(original: &Value, label: &str, change: fn(&mut Value), diagnostic: &str) {
    let mut forged = original.clone();
    change(&mut forged);
    let error = decode(&forged, "receive").unwrap_err();
    assert!(error.contains(diagnostic), "{label}: {error}");
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn actual_constructor_result_rejection_and_seven_arm_inventory() {
    let source = input(PathBuf::from(
        std::env::var_os("LLBC_DISPATCH_PREFIX_ACTUAL").unwrap(),
    ));
    let prefix = decode(&source, "on_event").unwrap();
    assert_eq!(
        (
            prefix.function,
            prefix.record,
            prefix.receiver,
            prefix.receiver_region
        ),
        (110, 17, 1, 1)
    );
    assert_eq!(
        (
            prefix.code,
            prefix.handle,
            prefix.event,
            prefix.event_nominal,
            prefix.event_field
        ),
        (2, 3, 4, 7, 0)
    );
    assert_eq!(
        (
            prefix.constructor,
            prefix.constructor_call,
            prefix.conversion,
            prefix.conversion_call
        ),
        (72, 1698, 141, 1710)
    );
    assert_eq!(
        (
            prefix.result_match,
            prefix.success_move,
            prefix.rejection_return,
            prefix.action_nominal,
            prefix.dispatch
        ),
        (1723, 1725, 1722, 18, 1863)
    );
    assert_eq!(
        prefix.arms.iter().map(|arm| arm.tag).collect::<Vec<_>>(),
        (0..=6_u32).collect::<Vec<_>>()
    );
    for (arm, anchor) in prefix
        .arms
        .iter()
        .zip([1740, 1757, 1774, 1791, 1808, 1825, 1858])
    {
        assert!(arm.statements.contains(&anchor));
    }
}

#[test]
#[ignore = "requires fresh host and wasm32 LLBC fixtures with positive and Drop variants"]
fn fresh_profiles_and_forged_witness_refusals() {
    let folder = PathBuf::from(std::env::var_os("LLBC_DISPATCH_PREFIX_FIXTURE").unwrap());
    for profile in ["host", "wasm32"] {
        let positive = input(folder.join(format!("{profile}.llbc")));
        let prefix = decode(&positive, "receive").unwrap();
        assert_eq!(
            prefix.arms.iter().map(|arm| arm.tag).collect::<Vec<_>>(),
            [2, 8, 13]
        );
        assert_ne!(prefix.event_nominal, prefix.record);
        let custom = input(folder.join(format!("{profile}-drop.llbc")));
        assert!(decode(&custom, "receive").is_err());

        refuse(
            &positive,
            "private function",
            |p| {
                function(p, "receive")["item_meta"]["attr_info"]["public"] = false.into();
            },
            ROOT,
        );
        refuse(
            &positive,
            "foreign receiver region",
            |p| {
                function(p, "receive")["body"]["Structured"]["locals"]["locals"][1]["ty"]["Untagged"]
                    ["Ref"][0]["Body"] = 9_000.into();
            },
            ROOT,
        );
        refuse(
            &positive,
            "reordered handle and code",
            |p| {
                recv(p)[3]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Local"] = 2.into();
            },
            FLOW,
        );
        refuse(
            &positive,
            "shortened code lifetime",
            |p| {
                recv(p)[11]["kind"]["StorageDead"] = 2.into();
            },
            FLOW,
        );
        refuse(
            &positive,
            "forged Copy provenance",
            |p| {
                recv(p)[9]["kind"]["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]
                    ["id"] = 900.into();
            },
            FLOW,
        );
        refuse(
            &positive,
            "effect inserted in constructor",
            |p| {
                let forged = recv(p)[4].clone();
                body(p, "wrap").insert(3, forged);
            },
            nominals::EVENT,
        );
        refuse(
            &positive,
            "foreign nominal owner",
            |p| {
                function(p, "wrap")["src"]["InherentImpl"]["self_ty"]["Untagged"]["Adt"]["id"] =
                    900.into();
            },
            nominals::EVENT,
        );
        refuse(
            &positive,
            "constructor uses different scalar",
            |p| {
                body(p, "wrap")[3]["kind"]["Assign"][1]["Aggregate"][1][0]["Move"]["kind"]["Local"] =
                    1.into();
            },
            nominals::EVENT,
        );
        refuse(
            &positive,
            "moved constructor parameter in unwind",
            |p| {
                recv(p)[4]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["StorageDead"] =
                    2.into();
            },
            UNWIND,
        );
        refuse(
            &positive,
            "unsafe conversion",
            |p| {
                function(p, "try_from")["signature"]["is_unsafe"] = true.into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "forged converter slot",
            |p| {
                function(p, "try_from")["src"]["TraitImpl"]["item_id"] = 1.into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "foreign impl method",
            |p| {
                let id = function(p, "try_from")["src"]["TraitImpl"]["impl_ref"]["id"].clone();
                let entry = p["translated"]["trait_impls"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|entry| entry["def_id"] == id)
                    .unwrap();
                entry["methods"][0]["skip_binder"]["id"] = 999.into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "wrong input label",
            |p| {
                body(p, "try_from")[1]["kind"]["Switch"]["data"]["branches"][0][0]["Untagged"]["kind"]
                    ["Integer"]["Unsigned"][1] = "3".into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "converter storage lifetime",
            |p| {
                body(p, "try_from")[5]["kind"]["StorageDead"] = 1.into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "converter's unknown input arm changed",
            |p| {
                let switch = &mut body(p, "try_from")[1]["kind"]["Switch"];
                switch["branches"][3]["statements"][2]["kind"]["Assign"][1]["Aggregate"][0]["Adt"]
                    [1] = 0.into();
            },
            nominals::CONVERSION,
        );
        refuse(
            &positive,
            "foreign Result nominal path",
            |p| {
                let result_id =
                    function(p, "try_from")["signature"]["output"]["Untagged"]["Adt"]["id"].clone();
                let ty = p["translated"]["type_decls"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|d| d["def_id"] == result_id)
                    .unwrap();
                ty["item_meta"]["name"]["Untagged"]["elem"]["Ident"][0] = "foreign".into();
            },
            nominals::RESULT,
        );
        refuse(
            &positive,
            "Result payload moved out of Err",
            |p| {
                recv(p)[14]["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"][1]["Field"]
                    [0] = 1.into();
            },
            FLOW,
        );
        refuse(
            &positive,
            "unknown code continues",
            |p| {
                recv(p)[12]["kind"]["Switch"]["branches"][1]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .pop();
            },
            REJECT,
        );
        refuse(
            &positive,
            "unknown code arm calls external function",
            |p| {
                let effects = recv(p)[4].clone();
                recv(p)[12]["kind"]["Switch"]["branches"][1]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .insert(2, effects);
            },
            REJECT,
        );
        refuse(
            &positive,
            "duplicate action discriminants",
            |p| {
                let action = function(p,"try_from")["signature"]["output"]["Untagged"]["Adt"]
                    ["generics"]["types"][0]["Untagged"]["Adt"]["id"].clone();
                let ty = p["translated"]["type_decls"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|d| d["def_id"] == action)
                    .unwrap();
                ty["kind"]["Enum"][1]["discriminant"] =
                    ty["kind"]["Enum"][0]["discriminant"].clone();
            },
            "duplicate enum variant or discriminant",
        );
        refuse(
            &positive,
            "duplicate dispatch arm index",
            |p| {
                recv(p)[16]["kind"]["Switch"]["data"]["branches"][1][1] = 0.into();
            },
            ARMS,
        );
        refuse(
            &positive,
            "reuse of spent Result",
            |p| {
                let result =
                    recv(p)[14]["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"][0]
                        .clone();
                recv(p)[16]["kind"]["Switch"]["branches"][0]["statements"][1]["kind"] =
                    json!({"Borrowck":{"FakeRead":result}});
            },
            ARMS,
        );
        refuse(
            &positive,
            "reuse of raw handle instead of the owned event",
            |p| {
                recv(p)[16]["kind"]["Switch"]["branches"][0]["statements"][1]["kind"] =
                    json!({"Borrowck":{"FakeRead":{"kind":{"Local":3},"ty":u32_type()}}});
            },
            ARMS,
        );
        refuse(
            &positive,
            "forged duplicate statement identity",
            |p| {
                recv(p)[16]["id"] = recv(p)[4]["id"].clone();
            },
            FLOW,
        );
    }
}

#[test]
#[ignore = "requires the unchanged TodoMVC LLBC and generated checked DOM bindings"]
fn submit_enters_an_existing_checked_event_leaf_before_the_model_loan() {
    let path = PathBuf::from(std::env::var_os("LLBC_DISPATCH_PREFIX_ACTUAL").unwrap());
    let input = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&input).unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_DISPATCH_PREFIX_BINDINGS").unwrap()).unwrap();
    // The legacy executable's test module has its own LLBC decoder types.
    let authorized_source: llbc_emit_js::llbc::Source = serde_json::from_slice(&input).unwrap();
    let authorities =
        llbc_emit_js::llbc_host_capabilities::resolve(&authorized_source, &bindings).unwrap();
    let records = crate::scalar_core::RecordContext {
        host_regions: authorities
            .into_iter()
            .map(|cap| (cap.declaration, cap.readonly_regions))
            .collect(),
        ..Default::default()
    };
    let root = nominals::function(&source, 110).unwrap();
    let prefix = check(&source, root).unwrap();
    let submit = prefix.arms.iter().find(|arm| arm.tag == 0).unwrap();
    assert!(submit.statements.contains(&1740));
    let leaf =
        readonly_host_leaf::check(&source, nominals::function(&source, 75).unwrap(), &records)
            .unwrap();
    assert_eq!(leaf.receiver, prefix.event_nominal);
    assert_eq!(leaf.host, 48);
    assert_eq!(
        leaf.arguments,
        [readonly_host_leaf::Input::ReceiverField(prefix.event_field)]
    );
    let add = nominals::function(&source, 103).unwrap();
    let steps = statements(&add.body["Structured"]["body"]).unwrap();
    let steps: Vec<_> = steps
        .iter()
        .filter_map(|step| step["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"].as_u64())
        .collect();
    assert_eq!(steps, [75, 128, 68, 143, 114]);
}

// Exercise the complete external ABI, alongside the original prefix tests.
#[test]
#[ignore = "requires both pinned dispatch profiles"]
fn fresh_scalar_writes_execute_one_selected_effect() {
    use core_ir as c;
    #[derive(Default)]
    struct Sink(Vec<(u64, u64)>);
    impl c::Host for Sink {
        fn call(
            &mut self,
            _: &c::HostCapability,
            args: &[c::Value],
        ) -> std::result::Result<c::Value, c::HostFailure> {
            let [
                c::Value::External(handle),
                c::Value::UInt {
                    value,
                    ty: c::UInt::U32,
                },
            ] = args
            else {
                panic!("unexpected dispatch effect")
            };
            self.0.push((handle.token(), *value));
            Ok(c::Value::Unit)
        }
    }
    let folder = PathBuf::from(std::env::var_os("LLBC_DISPATCH_PREFIX_FIXTURE").unwrap());
    let manifest=br#"{"roots":["receive"],"exports":[{"name":"receive","function":0}],"boundary":"checked_rust_scalars"}"#;
    let policy = br#"{"imports":{},"host_signatures":{}}"#;
    for profile in ["host", "wasm32"] {
        let input = fs::read(folder.join(format!("{profile}.llbc"))).unwrap();
        let (unit, _) =
            llbc_emit_js::compilation::compile_hosted_llbc_external(&input, manifest, policy)
                .unwrap();
        let abi = unit.external_abi().unwrap();
        assert_eq!(abi.roots, [c::FunctionId(0)]);
        assert_eq!(abi.capabilities.len(), 3);
        for effect in &abi.capabilities {
            assert_eq!(
                effect.effect,
                c::ExternalEffect::WriteDataField {
                    record: c::RecordId(0),
                    field: 0
                }
            );
        }
        let mut storage = unit.record_storage();
        let kind = c::ExternalType::Record {
            record: c::RecordId(0),
            access: c::RecordAccess::ReadWrite,
        };
        let mut calls = Sink::default();
        let word = |value| c::Value::UInt {
            ty: c::UInt::U32,
            value,
        };
        for code in [0, 2, 8, 13, u64::from(u32::MAX)] {
            for raw in [0, 99, u64::from(u32::MAX)] {
                calls.0.clear();
                let receiver = c::Value::External(c::ExternalHandle::new(kind, 91));
                assert_eq!(
                    unit.execute_with_host(
                        c::FunctionId(0),
                        &[receiver, word(code), word(raw)],
                        128,
                        &mut storage,
                        &mut calls
                    ),
                    Ok(c::Value::Unit)
                );
                let expected = match code {
                    2 | 13 => vec![(91, raw)],
                    8 => vec![(91, 0)],
                    _ => vec![],
                };
                assert_eq!(calls.0, expected);
            }
        }
    }
}
