//! Source-only witnesses for the generated App destructor. No App ABI,
//! storage conversion, listener removal or caller-loan admission is tested.
use super::Releases;
use crate::llbc as l;
use crate::scalar_core::{RecordContext, fieldless_enums, optional_drops, owned_text, vectors};
use serde_json::{Value, json};
use std::{collections::BTreeSet, fs, path::Path, process::Command};

fn name(meta: &l::ItemMeta) -> Option<&str> {
    meta.name.last().and_then(l::PathPart::ident)
}

fn retained_mount_drops(body: &Value, app: l::Id) -> Vec<&Value> {
    let mut pending = vec![body];
    let mut drops = Vec::new();
    while let Some(node) = pending.pop() {
        if let Some(cleanup) = node
            .pointer("/Call/on_unwind/statements")
            .and_then(Value::as_array)
        {
            drops.extend(cleanup.iter().filter_map(|statement| {
                let drop = statement.pointer("/kind/Drop")?;
                let place = drop.get("place")?;
                (place.pointer("/ty/Untagged/Adt/id")?.as_u64()? == app as u64
                    && place.pointer("/kind/Local")?.is_u64())
                .then_some(drop)
            }));
        }
        match node {
            Value::Array(nodes) => pending.extend(nodes),
            Value::Object(fields) => pending.extend(fields.values()),
            _ => {}
        }
    }
    assert!(
        !drops.is_empty(),
        "original mount has no local App unwind cleanup"
    );
    drops
}

fn verify(input: &Value, retained: bool) -> Result<bool, String> {
    let source: l::Source = serde_json::from_value(input.clone()).map_err(|e| e.to_string())?;
    assert!(!source.has_errors);
    assert_eq!(source.charon_version, "0.1.343");
    assert_eq!(source.translated.preset, "Aeneas");
    let option = l::option_schema::identify(&source)?;
    let app = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| name(&decl.item_meta) == Some("App"))
        .expect("App source declaration");
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        enums: fieldless_enums::Enums::identify(&source),
        owned_text: owned_text::Intrinsics::identify(&source)?,
        ..RecordContext::default()
    };
    assert!(!records.wire_scope);
    assert!(records.wire_records.is_empty());
    let scope = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| name(&d.item_meta) == Some(if retained { "mount" } else { "consume" }))
        .expect("App-owning native scope");
    let statements = scope.body["Structured"]["body"]["statements"]
        .as_array()
        .unwrap();
    let drops = if retained {
        retained_mount_drops(&scope.body, app.def_id)
    } else {
        vec![
            statements
                .iter()
                .find_map(|s| s["kind"].get("Drop"))
                .expect("scope's generated cleanup"),
        ]
    };
    let region_count = scope.body["Structured"]["bound_body_regions"]
        .as_u64()
        .unwrap();
    let proved = Releases::identify_records(&source, &records, &BTreeSet::from([app.def_id]));
    for drop in drops {
        let place: l::Place = serde_json::from_value(drop["place"].clone()).unwrap();
        let l::Type::Adt(adt) = place.ty.get() else {
            panic!("nominal owner");
        };
        assert_eq!(adt.id, app.def_id);
        if !proved.accepts(adt, &drop["fn_ptr"], &drop["kind"], region_count)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn named_local<'a>(input: &'a Value, table: &str, name: &str) -> &'a Value {
    let mut declarations = input["translated"][table]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|slot| slot.get("Ok"))
        .filter(|decl| {
            decl["item_meta"]["is_local"] == true
                && decl["item_meta"]["name"]
                    .pointer("/Untagged/elem")
                    .and_then(|leaf| leaf["Ident"][0].as_str())
                    == Some(name)
        });
    let declaration = declarations.next().expect("original local declaration");
    assert!(declarations.next().is_none());
    declaration
}

fn listener_element(input: &Value) -> u64 {
    let app = named_local(input, "type_decls", "App");
    let field = app["kind"]["Struct"]
        .as_array()
        .unwrap()
        .iter()
        .find(|field| field["name"] == "listeners")
        .expect("original App listener vector");
    field
        .pointer("/ty/Untagged/Adt/generics/types/0/Untagged/Adt/id")
        .and_then(Value::as_u64)
        .expect("original nominal listener vector element")
}

fn actual_app_destructor(input: &mut Value) -> &mut Vec<Value> {
    let mount = named_local(input, "fun_decls", "mount");
    let app = named_local(input, "type_decls", "App")["def_id"]
        .as_u64()
        .unwrap() as l::Id;
    let cleanups = retained_mount_drops(&mount["body"], app);
    let destructor = cleanups[0]["fn_ptr"]["kind"]["Fun"].as_u64().unwrap();
    assert!(
        cleanups
            .iter()
            .all(|drop| drop["fn_ptr"]["kind"]["Fun"] == destructor)
    );
    let declaration = input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == destructor)
        .unwrap();
    declaration["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires the exact retained full TodoMVC LLBC"]
fn retained_app_drops_model_then_listener_storage_and_preserves_unwind_order() {
    let path = std::env::var_os("LLBC_APP_DROP_ACTUAL").unwrap();
    let input = read(Path::new(&path));
    assert_eq!(verify(&input, true), Ok(true));
    type Control = (&'static str, fn(&mut Value));
    let controls: &[Control] = &[
        ("unexpected generated wire drop body", |d| {
            actual_app_destructor(d).swap(1, 2);
        }),
        (
            "wire release requires exact remaining-field cleanup order",
            |d| {
                actual_app_destructor(d)[1]["kind"]["Drop"]["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(0);
            },
        ),
        ("unexpected generated wire drop body", |d| {
            actual_app_destructor(d)[1]["kind"]["Drop"]["on_unwind"]["statements"][0]["kind"]["Drop"]
                ["place"]["kind"]["Projection"][1]["Field"][1] = json!(0);
        }),
        (
            "wire release requires exact remaining-field cleanup termination",
            |d| {
                actual_app_destructor(d)[1]["kind"]["Drop"]["on_unwind"]["statements"][0]["kind"]
                    ["Drop"]["on_unwind"]["statements"][1]["kind"] = json!("UnwindResume");
            },
        ),
        (
            "wire release requires exact remaining-field cleanup termination",
            |d| {
                actual_app_destructor(d)[1]["kind"]["Drop"]["on_unwind"]["statements"][0]["kind"]
                    ["Drop"]["on_unwind"]["statements"][1]["kind"]["UnwindTerminate"][1]["id"] =
                    json!(99999);
            },
        ),
        ("conditional Vec drop instantiation mismatch", |d| {
            let types =
                &mut actual_app_destructor(d)[2]["kind"]["Drop"]["fn_ptr"]["generics"]["types"];
            types[1] = types[0].clone();
        }),
        (
            "wire release lacks a closed scalar element and no-custom-drop witness",
            |d| {
                let listener_id = listener_element(d);
                let listener = d["translated"]["type_decls"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|t| t["def_id"] == listener_id)
                    .unwrap();
                listener["kind"]["Struct"][0]["ty"]["Untagged"]["Scalar"] = json!({
                    "Integer":{"Signed":"I32"}
                });
            },
        ),
        (
            "wire release lacks a closed scalar element and no-custom-drop witness",
            |d| {
                let listener_id = listener_element(d);
                let table = d["translated"]["trait_impls"].as_array_mut().unwrap();
                let mut impl_ = table
                    .iter()
                    .filter_map(|slot| slot.get("Ok"))
                    .find(|entry| {
                        entry["src"] == "Normal"
                            && entry["impl_trait"]["generics"]["types"][0]["Untagged"]["Adt"]["id"]
                                .is_u64()
                    })
                    .unwrap()
                    .clone();
                impl_["def_id"] = json!(99999);
                impl_["impl_trait"]["generics"]["types"][0]["Untagged"]["Adt"]["id"] =
                    json!(listener_id);
                table.push(json!({"Ok":impl_}));
            },
        ),
        ("unexpected generated wire drop body", |d| {
            let app_id = named_local(d, "type_decls", "App")["def_id"]
                .as_u64()
                .unwrap();
            let app = d["translated"]["type_decls"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .filter_map(|slot| slot.get_mut("Ok"))
                .find(|t| t["def_id"] == app_id)
                .unwrap();
            app["kind"]["Struct"][1]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]
                ["Scalar"] = json!("Bool");
        }),
    ];
    for (reason, change) in controls {
        let mut altered = input.clone();
        change(&mut altered);
        assert_ne!(altered, input);
        assert_eq!(verify(&altered, true).err().as_deref(), Some(*reason));
    }
}

#[test]
#[ignore = "requires fresh pinned source extracts and native app-drop fixture"]
fn ordered_closed_source_app_witness_refuses_real_custom_listener_drop() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_APP_DROP_FIXTURE").unwrap());
    let result = Command::new(stage.join("native")).output().unwrap();
    assert!(result.status.success() && result.stderr.is_empty());
    assert_eq!(
        result.stdout,
        b"native ordered product retirement has no listener operation\n"
    );
    for profile in ["host", "wasm32"] {
        let source = read(&stage.join(format!("{profile}.llbc")));
        assert_eq!(verify(&source, false), Ok(true));
        let custom = read(&stage.join(format!("{profile}-custom.llbc")));
        assert!(verify(&custom, false).is_err());
    }
}
