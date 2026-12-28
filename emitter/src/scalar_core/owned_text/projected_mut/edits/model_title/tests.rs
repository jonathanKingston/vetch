use super::*;
use std::{fs, path::Path};

fn authority(source: &l::Source, actual: bool) -> Authority<'_> {
    let editor = if actual {
        declared(source, 120).unwrap()
    } else {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("revise"))
            .unwrap()
    };
    let remove = if actual {
        declared(source, 117).unwrap()
    } else {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| {
                decl.item_meta.is_local
                    && decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("remove")
            })
            .unwrap()
    };
    let model = editor.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .unwrap() as l::Id;
    let model_decl = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|x| x.def_id == model)
        .unwrap();
    let vector_field = usize::from(!actual);
    let task = model_decl.kind["Struct"][vector_field]["ty"]["Untagged"]["Adt"]["generics"]["types"]
        [0]["Untagged"]["Adt"]["id"]
        .as_u64()
        .unwrap() as l::Id;
    Authority {
        editor,
        remove,
        model,
        task,
        vector_field,
        id_field: usize::from(!actual),
        title_field: if actual { 2 } else { 0 },
    }
}
fn context(source: &l::Source) -> RecordContext<'_> {
    RecordContext {
        owned_text: Intrinsics::identify(source).unwrap(),
        vectors: crate::scalar_core::vectors::Intrinsics::identify(source).unwrap(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    }
}
fn replay(path: &Path, actual: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let witness = check(&source, &context(&source), authority(&source, actual))
        .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    if actual {
        assert_eq!(
            [
                witness.loop_site,
                witness.index_site,
                witness.compare,
                witness.construct,
                witness.release_old,
                witness.write,
                witness.write_on_unwind,
                witness.retire_temporary
            ],
            [2543, 2465, 2476, 2488, 2504, 2505, 2490, 2512]
        );
        assert_eq!(witness.index_declaration, 171);
        assert_eq!(
            [
                witness.remove_site,
                witness.length,
                witness.bound,
                witness.increment,
                witness.no_match
            ],
            [2413, 2442, 2444, 2534, 2551]
        );
    }
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    for (id, path, value) in [
        (
            witness.remove_site,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.editor),
        ),
        (witness.bound, "/kind/Assign/1/BinaryOp/0", json!("Le")),
        (
            witness.increment,
            "/kind/Assign/1/BinaryOp/2/Const/Untagged/kind/Integer/Unsigned/1",
            json!("0"),
        ),
        (
            witness.no_match,
            "/kind/Assign/1/Use/0/Const/Untagged/kind/Bool",
            json!(true),
        ),
        (
            witness.index_site,
            "/kind/Call/call/args/1/Move/kind/Local",
            json!(2),
        ),
        (
            witness.index_site,
            "/kind/Call/call/func/Regular/generics/types/3",
            boolean(),
        ),
        (
            witness.index_site,
            "/kind/Call/call/func/Regular/generics/trait_refs/0/skip_binder/Untagged/kind/TraitImpl/id",
            json!(999999),
        ),
        (witness.compare, "/kind/Assign/1/BinaryOp/0", json!("Ne")),
        (
            witness.construct,
            "/kind/Call/call/args/0/Move/kind/Local",
            json!(3),
        ),
        (
            witness.release_old,
            "/kind/Drop/kind",
            json!("Unconditional"),
        ),
        (
            witness.write,
            "/kind/Assign/0/kind/Projection/1/Field/1",
            json!(authority(&source, actual).id_field),
        ),
        (
            witness.write_on_unwind,
            "/kind/Assign/1/Use/0/Move/kind/Local",
            json!(2),
        ),
        (
            witness.retire_temporary,
            "/kind/Drop/on_unwind/statements/0/kind/StorageDead",
            json!(2),
        ),
    ] {
        let mut doc = original.clone();
        let editor = doc["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|x| x["def_id"] == witness.editor)
            .unwrap();
        *statement(&mut editor["body"]["Structured"]["body"], id)
            .unwrap()
            .pointer_mut(path)
            .unwrap() = value;
        let bad: l::Source = serde_json::from_value(doc).unwrap();
        assert!(
            check(&bad, &context(&bad), authority(&bad, actual)).is_err(),
            "accepted altered {id}{path}"
        );
    }
}

fn statement(value: &mut Value, id: u64) -> Option<&mut Value> {
    if value.get("id").and_then(Value::as_u64) == Some(id) && value.get("kind").is_some() {
        return Some(value);
    }
    match value {
        Value::Object(fields) => fields.values_mut().find_map(|value| statement(value, id)),
        Value::Array(items) => items.iter_mut().find_map(|value| statement(value, id)),
        _ => None,
    }
}

#[test]
#[ignore = "requires retained TodoMVC and fresh native and wasm32 model edit extractions"]
fn unchanged_and_independent_model_title_schedules() {
    let actual = std::env::var_os("LLBC_EDIT_SOURCE_ACTUAL").unwrap();
    replay(Path::new(&actual), true);
    let fixtures = std::env::var_os("LLBC_EDIT_MODEL_FIXTURES").unwrap();
    for target in ["host", "wasm32"] {
        replay(&Path::new(&fixtures).join(format!("{target}.llbc")), false);
    }
}
