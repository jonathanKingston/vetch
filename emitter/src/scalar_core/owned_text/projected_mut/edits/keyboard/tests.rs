use super::*;
use std::{fs, path::Path};

const BINDINGS: &[u8] = br#"{
  "imports":{
    "key_from":["./fixture.mjs","key_from"],"prevent_for":["./fixture.mjs","prevent_for"],
    "compare_words":["./fixture.mjs","compare_words"]
  },
  "host_signatures":{
    "key_from":[["u32"],"text"],"prevent_for":[["u32"],"unit"],
    "compare_words":[["text","text"],"bool"]
  }
}"#;

fn authority(source: &l::Source, actual: bool) -> Authority<'_> {
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
    };
    let [handler, matches, key, compare, prevent, finish] = if actual {
        [108, 102, 74, 24, 75, 107].map(|id| declared(source, id).unwrap())
    } else {
        ["handle", "inside", "read", "compare", "prevent", "finalize"].map(named)
    };
    let nominal = |index: usize| {
        handler.signature["inputs"][index]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
            .as_u64()
            .unwrap() as l::Id
    };
    Authority {
        narrow: None,
        handler,
        matches,
        key,
        compare,
        prevent,
        finish,
        app: nominal(0),
        event: nominal(1),
        editing_field: usize::from(actual),
        selector: if actual { ".edit" } else { ".key 🦀" },
        keys: if actual {
            ["Enter", "Escape"]
        } else {
            ["Apply", "Cancel"]
        },
    }
}
fn context<'a>(source: &'a l::Source, bytes: &[u8], bind: &[u8]) -> RecordContext<'a> {
    let alternate = serde_json::from_slice(bytes).unwrap();
    let approved = llbc_emit_js::llbc_host_capabilities::resolve(&alternate, bind).unwrap();
    RecordContext {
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
    let context_ = context(&source, &bytes, bindings);
    let witness = check(&source, &context_, authority(&source, actual))
        .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    let [first, second] = &witness.order;
    if actual {
        assert_eq!(
            [
                witness.presence,
                witness.matched,
                witness.key,
                first.view,
                first.compare,
                first.prevent,
                first.finish,
                second.view,
                second.compare,
                second.prevent,
                second.finish,
                witness.release
            ],
            [
                930, 946, 957, 974, 991, 1008, 1025, 1049, 1066, 1083, 1100, 1121
            ]
        );
    }
    let mut wrong = authority(&source, actual);
    wrong.keys.swap(0, 1);
    assert_eq!(check(&source, &context_, wrong), Err(SELECTOR.into()));
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    for (id, path, value) in [
        (witness.presence, "/kind/Switch/data/fallback", json!(0)),
        (
            witness.matched,
            "/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (
            witness.key,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.matches),
        ),
        (
            first.view,
            "/kind/Call/on_unwind/statements/0/kind/Drop/kind",
            json!("Unconditional"),
        ),
        (
            first.compare,
            "/kind/Call/call/args/0/Move/kind/Local",
            json!(2),
        ),
        (
            first.prevent,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.finish),
        ),
        (
            first.finish,
            "/kind/Call/call/args/2/Const/Untagged/kind/Bool",
            json!(false),
        ),
        (
            second.view,
            "/kind/Call/call/func/Regular/generics/regions/0/Body",
            json!(999999),
        ),
        (
            second.compare,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.matches),
        ),
        (
            second.prevent,
            "/kind/Call/on_unwind/statements/0/kind/Drop/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (
            second.finish,
            "/kind/Call/call/args/2/Const/Untagged/kind/Bool",
            json!(true),
        ),
        (
            witness.release,
            "/kind/Drop/on_unwind/statements/2/kind",
            json!("Return"),
        ),
    ] {
        let mut document = original.clone();
        let decl = document["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|decl| decl["def_id"] == witness.handler)
            .unwrap();
        *statement(&mut decl["body"]["Structured"]["body"], id)
            .unwrap()
            .pointer_mut(path)
            .unwrap() = value;
        let bad: l::Source = serde_json::from_value(document).unwrap();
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
#[ignore = "requires retained TodoMVC and fresh native and wasm32 keyboard extractions"]
fn unchanged_and_independent_keyboard_schedules() {
    let actual = std::env::var_os("LLBC_EDIT_SOURCE_ACTUAL").unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_EDIT_SOURCE_BINDINGS").unwrap()).unwrap();
    replay(Path::new(&actual), &bindings, true);
    let fixtures = std::env::var_os("LLBC_EDIT_KEY_FIXTURES").unwrap();
    for target in ["host", "wasm32"] {
        replay(
            &Path::new(&fixtures).join(format!("{target}.llbc")),
            BINDINGS,
            false,
        );
    }
}
