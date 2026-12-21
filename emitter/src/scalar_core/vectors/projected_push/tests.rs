use super::*;
use serde_json::json;
use std::{fs, path::Path};

fn name(declaration: &l::Declaration) -> Option<&str> {
    declaration
        .item_meta
        .name
        .last()
        .and_then(l::PathPart::ident)
}

fn catalog(input: &Value, function_name: &str) -> Result<Catalog> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    assert_eq!(source.charon_version, "0.1.343");
    assert!(!source.has_errors);
    assert_eq!(source.translated.preset, "Aeneas");
    let declaration = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|declaration| name(declaration) == Some(function_name))
        .unwrap();
    Catalog::build(&source, declaration, &Intrinsics::identify(&source)?)
}

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires the exact retained full TodoMVC LLBC"]
fn retained_mount_lists_all_seven_projected_pushes() {
    let input = read(std::env::var_os("LLBC_PROJECTED_PUSH_ACTUAL").unwrap());
    let catalog = catalog(&input, "mount").unwrap();
    let expected = [
        (75, 1333, 92, 1375),
        (99, 1382, 116, 1424),
        (123, 1431, 140, 1473),
        (147, 1480, 164, 1522),
        (171, 1529, 188, 1571),
        (195, 1578, 212, 1620),
        (219, 1627, 233, 1666),
    ];
    assert_eq!(catalog.sites().count(), expected.len());
    for (ordinal, (reservation, borrow_id, call, call_id)) in expected.into_iter().enumerate() {
        let found = catalog.at_reservation(reservation).unwrap();
        assert_eq!(
            found.reservation,
            Site {
                position: reservation,
                statement_id: borrow_id
            }
        );
        assert_eq!(
            found.call,
            Site {
                position: call,
                statement_id: call_id
            }
        );
        assert!(std::ptr::eq(found, catalog.at_call(call).unwrap()));
        assert_eq!((found.owner, found.owner_type, found.field), (8, 17, 2));
        assert_eq!(found.loan, 28 + ordinal * 8);
        assert_eq!(local(&found.element), Some(found.loan + 1));
        assert_eq!(local(&found.destination), Some(found.loan - 1));
        assert!(matches!(found.element.ty.get(), l::Type::Adt(adt) if adt.id == 8));
    }
}

fn statements(input: &mut Value) -> &mut Vec<Value> {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            decl["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|last| last["Ident"][0] == "append")
        })
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn refuses(baseline: &Value, expected: &str, alter: impl FnOnce(&mut Vec<Value>)) {
    let mut changed = baseline.clone();
    alter(statements(&mut changed));
    match catalog(&changed, "append") {
        Ok(_) => panic!("expected: {expected}"),
        Err(error) => assert_eq!(error, expected),
    }
}

#[test]
#[ignore = "requires fresh pinned Charon extractions of the scoped Rust fixture"]
fn fresh_charon_projected_push_source_guards() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_PROJECTED_PUSH_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        let admitted = catalog(&input, "append").unwrap();
        let found = admitted.sites().next().unwrap();
        assert_eq!(admitted.sites().count(), 1);
        assert_eq!((found.owner, found.field), (2, 1));
        assert_eq!((found.reservation.position, found.call.position), (10, 16));
        assert_eq!(catalog(&input, "direct").unwrap().sites().count(), 0);
        assert_eq!(
            catalog(&input, "through_reference").err().unwrap(),
            "projected Vec::push requires a declared direct owned product field"
        );
        let borrow = found.reservation.position;
        let call = found.call.position;
        let owner_scope = "projected Vec::push preparation changes owner scope or control flow";
        let owner_access = "projected Vec::push preparation accesses its owner";
        let origin = "projected Vec::push requires a declared direct owned product field";
        let escaping = "projected Vec::push loan or call temporary escapes its scope";
        let instantiation = "Vec::push call instantiation mismatch";
        assert_eq!(
            catalog(&input, "touched_owner").err().unwrap(),
            owner_access
        );

        refuses(&input, origin, |still| {
            still[borrow]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"]
                [1] = json!(0);
        });
        refuses(&input, origin, |still| {
            still[borrow]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"]
                [0] = json!(0);
        });
        refuses(&input, owner_access, |still| {
            let root =
                still[borrow]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0].clone();
            let mut alias = still[borrow].clone();
            alias["kind"]["Assign"][0]["kind"]["Local"] = json!(1_000);
            alias["kind"]["Assign"][1]["Ref"]["place"] = root;
            still.insert(borrow + 1, alias);
        });
        refuses(&input, owner_access, |still| {
            let root =
                still[borrow]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0].clone();
            still[call - 2]["kind"]["Call"]["call"]["args"][0] = json!({"Move":root});
        });
        refuses(&input, owner_scope, |still| {
            let mut dead = still[borrow + 1].clone();
            dead["id"] = json!(10_001);
            dead["kind"] = json!({"StorageDead":found.owner});
            still.insert(borrow + 1, dead);
        });
        refuses(&input, owner_scope, |still| {
            still[call - 1]["kind"] = json!("Return");
        });
        refuses(&input, escaping, |still| {
            let receiver = still[call]["kind"]["Call"]["call"]["args"][0]["Move"].clone();
            let mut extra = still[call + 1].clone();
            extra["id"] = json!(10_001);
            extra["kind"] = json!({"Borrowck":{"FakeRead":receiver}});
            still.insert(call + 1, extra);
        });
        refuses(&input, escaping, |still| {
            let mut extra = still[call + 2].clone();
            extra["id"] = json!(10_001);
            assert_eq!(extra["kind"], json!({"StorageDead":found.loan}));
            still.insert(call + 3, extra);
        });
        refuses(&input, escaping, |still| {
            let mut duplicate = still[call].clone();
            duplicate["id"] = json!(10_001);
            still.insert(call + 1, duplicate);
        });
        refuses(
            &input,
            "Vec::push requires two moved local operands",
            |still| {
                let receiver = still[call]["kind"]["Call"]["call"]["args"][0]["Move"].take();
                still[call]["kind"]["Call"]["call"]["args"][0] = json!({"Copy":[receiver, null]});
            },
        );
        refuses(
            &input,
            "Vec::push requires a two-phase receiver loan",
            |still| {
                still[borrow]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut");
            },
        );
        refuses(
            &input,
            "borrow metadata must be the exact unit constant",
            |still| {
                still[borrow]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["kind"]
                    ["Adt"][0] = json!(0);
            },
        );
        refuses(
            &input,
            "Vec::push requires its canonical unit pointer metadata",
            |still| {
                still[borrow]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"]
                    ["Untagged"]["Adt"]["id"] = json!(7_000);
            },
        );
        refuses(
            &input,
            "projected Vec::push receiver or body region mismatch",
            |still| {
                still[borrow]["kind"]["Assign"][0]["ty"]["Untagged"]["Ref"][0]["Body"] =
                    json!(7_000);
            },
        );
        refuses(
            &input,
            "projected Vec::push receiver or body region mismatch",
            |still| {
                still[call]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][0]
                    ["Body"] = json!(7_000);
            },
        );
        refuses(&input, instantiation, |still| {
            still[call]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"][1]["Untagged"]
                ["Adt"]["id"] = json!(7_000);
        });
        refuses(&input, instantiation, |still| {
            still[call]["kind"]["Call"]["dest"]["ty"]["Untagged"]["Adt"]["id"] = json!(7_000);
        });
    }
}
