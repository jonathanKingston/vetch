use super::*;
use crate::llbc_host_capabilities;
use crate::scalar_core::{fieldless_enums, optional_drops, owned_text, vectors};
use serde_json::{Value, json};
use std::fs;

fn input(env: &str) -> Value {
    serde_json::from_slice(&fs::read(std::env::var_os(env).unwrap()).unwrap()).unwrap()
}

fn named(source: &l::Source, name: &str) -> l::Id {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
        .def_id
}

fn verify(doc: &Value, bindings: &[u8], symbol: &str) -> Result<Sites> {
    let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
    let authorized = llbc_host_capabilities::resolve(&source, bindings)?
        .into_iter()
        .find(|host| host.symbol == symbol)
        .unwrap();
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        owned_text: owned_text::Intrinsics::identify(&source)?,
        enums: fieldless_enums::Enums::identify(&source),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        ..RecordContext::default()
    };
    check(
        &source,
        named(&source, "apply"),
        named(&source, "render"),
        &authorized,
        &records,
    )
}

#[test]
#[ignore = "requires unchanged full TodoMVC LLBC and checked DOM bindings"]
fn unchanged_apply_separates_save_model_from_fresh_render_model_and_editing() {
    let mut document = input("LLBC_APPLY_WINDOW_ACTUAL");
    let bindings = fs::read(std::env::var_os("LLBC_APPLY_WINDOW_BINDINGS").unwrap()).unwrap();
    let run = |doc: &Value| verify(doc, &bindings, "dom_write_json");
    let sites = run(&document).unwrap();
    assert_eq!(sites.branch, 139);
    assert_eq!(sites.key, "todos-rust-llbc");
    assert_eq!(
        sites.save_model,
        Projection {
            field: 0,
            capture: 108,
            forward: 109
        }
    );
    assert_eq!(
        sites.render_model,
        Projection {
            field: 0,
            capture: 145,
            forward: 146
        }
    );
    assert_eq!(
        sites.render_editing,
        Projection {
            field: 1,
            capture: 149,
            forward: 150
        }
    );
    assert_eq!(sites.write.producer, 126);
    assert_eq!(sites.write.producer_call, 113);
    assert_eq!(sites.write.host, 139);
    assert_eq!(sites.write.call, 124);
    assert_eq!(sites.render_function, 137);
    assert_eq!(sites.render_call, 154);

    let root = "/translated/fun_decls/100/Ok/body/Structured/body/statements";
    let saved = format!("{root}/3/kind/Switch/branches/0/statements");
    let skipped = format!("{root}/3/kind/Switch/branches/1/statements");
    for (path, replacement) in [
        (
            format!("{root}/2/kind/Assign/1/Use/0/Copy/0/kind/Local"),
            json!(3),
        ),
        (
            format!("{root}/2/kind/Assign/1/Use/0/Copy/1/Untagged/kind/TraitImpl/id"),
            json!(6),
        ),
        (format!("{root}/3/kind/Switch/data/fallback"), json!(1)),
        (
            format!(
                "{saved}/3/kind/Assign/1/Ref/ptr_metadata/Const/Untagged/kind/Integer/Unsigned/1"
            ),
            json!("14"),
        ),
        (
            format!("{saved}/10/kind/Assign/1/Ref/place/kind/Projection/1/Field/1"),
            json!(1),
        ),
        (
            format!("{saved}/11/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local"),
            json!(1),
        ),
        (
            format!("{saved}/12/kind/Call/call/args/0/Move/kind/Local"),
            json!(11),
        ),
        (
            format!("{saved}/12/kind/Call/on_unwind/statements/0/kind/StorageDead"),
            json!(1),
        ),
        (
            format!("{saved}/16/kind/Call/call/func/Regular/kind/Fun"),
            json!(137),
        ),
        (format!("{saved}/21/kind"), json!({"StorageDead":14})),
        (format!("{root}/7/id"), json!(154)),
        (
            format!(
                "{root}/8/kind/Assign/1/Ref/place/kind/Projection/0/kind/Projection/0/kind/Local"
            ),
            json!(2),
        ),
        (
            format!("{root}/9/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local"),
            json!(11),
        ),
        (
            format!("{root}/12/kind/Assign/1/Ref/place/kind/Projection/1/Field/1"),
            json!(0),
        ),
        (
            format!("{root}/14/kind/Call/call/func/Regular/generics/regions/0/Body"),
            json!(9999),
        ),
        (
            format!("{root}/14/kind/Call/on_unwind/statements/1/kind/StorageDead"),
            json!(2),
        ),
    ] {
        let old = std::mem::replace(document.pointer_mut(&path).unwrap(), replacement);
        assert!(run(&document).is_err(), "{path}");
        *document.pointer_mut(&path).unwrap() = old;
    }
    fn steps<'a>(document: &'a mut Value, path: &str) -> &'a mut Vec<Value> {
        document.pointer_mut(path).unwrap().as_array_mut().unwrap()
    }
    for (a, b) in [(8, 12), (9, 14), (14, 16)] {
        steps(&mut document, root).swap(a, b);
        assert!(run(&document).is_err(), "swap {a} with {b}");
        steps(&mut document, root).swap(a, b);
    }
    let hidden = document.pointer(&format!("{saved}/16")).unwrap().clone();
    steps(&mut document, &skipped).push(hidden);
    assert!(run(&document).is_err(), "write on false branch");
}

const FIXTURE: &[u8] = br#"{
    "imports":{"persist":["./fixture-host.mjs","persist"]},
    "host_signatures":{"persist":[["text","{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"],"unit"]}
}"#;

#[test]
#[ignore = "requires pinned fresh host or wasm32 LLBC"]
fn fresh_apply_recipe_does_not_depend_on_nominal_or_statement_ids() {
    let sites = verify(&input("LLBC_APPLY_WINDOW_FIXTURE"), FIXTURE, "persist").unwrap();
    assert_eq!(sites.key, "fixture-apply");
    assert_eq!(sites.save_model.field, sites.render_model.field);
    assert_ne!(sites.save_model.capture, sites.render_model.capture);
    assert_eq!(sites.render_editing.field, 1);
}
