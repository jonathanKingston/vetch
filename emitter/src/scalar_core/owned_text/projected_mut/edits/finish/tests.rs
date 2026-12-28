use super::*;
use std::{fs, path::Path};

const BINDINGS: &[u8] = br#"{
  "imports":{
    "look":["./fixture.mjs","look"],"read_id":["./fixture.mjs","read_id"],
    "read_text":["./fixture.mjs","read_text"]
  },
  "host_signatures":{
    "look":[["u32","text"],"u32"],"read_id":[["u32"],"u32"],"read_text":[["u32"],"text"]
  }
}"#;

fn authority(source: &l::Source, actual: bool) -> Authority<'_> {
    let original = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
    };
    let [handler, target_id, closest, read_value, edit, apply] = if actual {
        [107, 101, 73, 68, 120, 100].map(|id| declared(source, id).unwrap())
    } else {
        [
            "finalize",
            "looked_up_id",
            "lookup",
            "text",
            "edit",
            "refresh",
        ]
        .map(original)
    };
    let nominal = |index: usize| {
        handler.signature["inputs"][index]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
            .as_u64()
            .unwrap() as l::Id
    };
    let element = closest.signature["output"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]
        ["Adt"]["id"]
        .as_u64()
        .unwrap() as l::Id;
    Authority {
        handler,
        target_id,
        closest,
        read_value,
        edit,
        apply,
        app: nominal(0),
        event: nominal(1),
        element,
        editing_field: usize::from(actual),
        model_field: usize::from(!actual),
        selector: if actual { ".edit" } else { ".finish 🦀" },
    }
}

fn context<'a>(source: &'a l::Source, bytes: &[u8], bind: &[u8]) -> RecordContext<'a> {
    let alternate = serde_json::from_slice(bytes).unwrap();
    let approved = llbc_emit_js::llbc_host_capabilities::resolve(&alternate, bind).unwrap();
    let option = l::option_schema::identify(source).unwrap();
    RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        owned_text: Intrinsics::identify(source).unwrap(),
        host_regions: approved
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    }
}

fn replay(path: &Path, bindings: &[u8], actual: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let witness = check(
        &source,
        &context(&source, &bytes, bindings),
        authority(&source, actual),
    )
    .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    if actual {
        assert_eq!(
            [
                witness.editing,
                witness.target,
                witness.same_id,
                witness.closest,
                witness.clear,
                witness.value,
                witness.model,
                witness.view,
                witness.update,
                witness.persist
            ],
            [912, 736, 747, 776, 786, 804, 810, 833, 851, 886]
        );
    }
    let cases = [
        (witness.editing, "/kind/Switch/data/fallback", json!(0)),
        (
            witness.target,
            "/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (witness.same_id, "/kind/Assign/1/BinaryOp/0", json!("Ne")),
        (
            witness.closest,
            "/kind/Call/call/func/Regular/generics/regions/1/Body",
            json!(999999),
        ),
        (
            witness.clear,
            "/kind/Assign/0/kind/Projection/1/Field/1",
            json!(witness.model_field),
        ),
        (
            witness.value,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.target_id),
        ),
        (witness.model, "/kind/Assign/1/Ref/kind", json!("Shared")),
        (
            witness.view,
            "/kind/Call/on_unwind/statements/0/kind/Drop/kind",
            json!("Unconditional"),
        ),
        (
            witness.update,
            "/kind/Call/call/args/1/Move/kind/Local",
            json!(3),
        ),
        (
            witness.persist,
            "/kind/Call/call/args/1",
            json!({"Const":bool_constant(true)}),
        ),
    ];
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    for (id, path, value) in cases {
        let mut doc = original.clone();
        let declaration = doc["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|decl| decl["def_id"] == witness.handler)
            .unwrap();
        *statement(&mut declaration["body"]["Structured"]["body"], id)
            .unwrap()
            .pointer_mut(path)
            .unwrap() = value;
        let bad: l::Source = serde_json::from_value(doc).unwrap();
        assert!(
            check(
                &bad,
                &context(&bad, &bytes, bindings),
                authority(&bad, actual)
            )
            .is_err(),
            "accepted alteration {id}{path}"
        );
    }
}

fn statement(body: &mut Value, id: u64) -> Option<&mut Value> {
    for row in body["statements"].as_array_mut()? {
        if row["id"] == id {
            return Some(row);
        }
        if let Some(branches) = row["kind"]["Switch"]["branches"].as_array_mut() {
            for branch in branches {
                if let Some(found) = statement(branch, id) {
                    return Some(found);
                }
            }
        }
    }
    None
}

#[test]
#[ignore = "requires retained TodoMVC and fresh native and wasm32 finish-edit extractions"]
fn unchanged_and_independent_finish_edit_schedules() {
    let actual = std::env::var_os("LLBC_EDIT_SOURCE_ACTUAL").unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_EDIT_SOURCE_BINDINGS").unwrap()).unwrap();
    replay(Path::new(&actual), &bindings, true);
    let fixtures = std::env::var_os("LLBC_EDIT_FINISH_FIXTURES").unwrap();
    for target in ["host", "wasm32"] {
        replay(
            &Path::new(&fixtures).join(format!("{target}.llbc")),
            BINDINGS,
            false,
        );
    }
}
