use super::*;
use std::fs;

fn named<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn authority(source: &l::Source, actual: bool) -> Authority<'_> {
    let [handler, matches, target_id, apply] = if actual {
        [106, 102, 101, 100].map(|id| declared(source, id).unwrap())
    } else {
        ["select", "selector", "lookup", "consume"].map(|name| named(source, name))
    };
    let nominal = |index| {
        handler.signature["inputs"][index]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
            .as_u64()
            .unwrap() as l::Id
    };
    Authority {
        handler,
        matches,
        target_id,
        apply,
        app: nominal(0usize),
        event: nominal(1usize),
        editing_field: usize::from(actual),
        selector: if actual {
            ".todo-list label"
        } else {
            ".fixture label 🦀"
        },
    }
}

fn context(source: &l::Source) -> RecordContext<'_> {
    RecordContext {
        owned_text: Intrinsics::identify(source).unwrap(),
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

fn replay(path: &std::path::Path, actual: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let records = context(&source);
    let witness = check(&source, &records, authority(&source, actual)).unwrap();
    assert_eq!(witness.selector, authority(&source, actual).selector);
    assert_eq!(witness.editing_field, usize::from(actual));
    if actual {
        assert_eq!(
            [
                witness.matches_site,
                witness.selected,
                witness.id_site,
                witness.write,
                witness.apply_site
            ],
            [673, 683, 693, 695, 703]
        );
    }
    let mut wrong_selector = authority(&source, actual);
    wrong_selector.selector = ".unrelated";
    assert_eq!(
        check(&source, &records, wrong_selector),
        Err(SELECTOR.into())
    );
    let other: l::Source = serde_json::from_slice(&bytes).unwrap();
    let mut wrong_id = authority(&source, actual);
    wrong_id.target_id = authority(&other, actual).target_id;
    assert!(check(&source, &records, wrong_id).is_err());
    let mut wrong_field = authority(&source, actual);
    wrong_field.editing_field ^= 1;
    assert!(check(&source, &records, wrong_field).is_err());

    let original: Value = serde_json::from_slice(&bytes).unwrap();
    let mut faults = vec![
        ("3/kind/Assign/1/Ref/kind", json!("Mut")),
        (
            "6/kind/Assign/1/Ref/ptr_metadata/Const/Untagged/kind/Integer/Unsigned/1",
            json!("0"),
        ),
        (
            "7/kind/Assign/1/Ref/ptr_metadata/Read/kind/Projection/0/kind/Local",
            json!(5),
        ),
        (
            "8/kind/Call/call/func/Regular/generics/regions/0/Body",
            json!(999999),
        ),
        (
            "8/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        ("9/kind/Switch/data/fallback", json!(1)),
        (
            "9/kind/Switch/branches/1/statements/1/kind/StorageDead",
            json!(3),
        ),
        (
            "15/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local",
            json!(1),
        ),
        (
            "16/kind/Call/call/func/Regular/kind/Fun",
            json!(witness.matches),
        ),
        ("18/kind/Assign/1/Use/0/Move/kind/Local", json!(3)),
        ("22/kind/Assign/1/Ref/ptr_metadata", Value::Null),
        (
            "23/kind/Call/call/args/1/Const/Untagged/kind/Bool",
            json!(true),
        ),
        ("23/kind/Call/on_unwind/statements/2/kind", json!("Return")),
        ("24/kind/StorageDead", json!(8)),
    ];
    faults.push(("23/id", json!(witness.write)));
    for (suffix, replacement) in faults {
        let mut bad = original.clone();
        let declaration = bad["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|decl| decl["def_id"] == witness.handler)
            .unwrap();
        *declaration
            .pointer_mut(&format!("/body/Structured/body/statements/{suffix}"))
            .expect(suffix) = replacement;
        let bad: l::Source = serde_json::from_value(bad).unwrap();
        assert!(
            check(&bad, &context(&bad), authority(&bad, actual)).is_err(),
            "accepted altered source at {suffix}"
        );
    }
}

#[test]
#[ignore = "requires retained TodoMVC and freshly extracted native and wasm32 fixtures"]
fn unchanged_and_independent_begin_edit_schedules() {
    let actual = std::env::var_os("LLBC_EDIT_SOURCE_ACTUAL").unwrap();
    replay(std::path::Path::new(&actual), true);
    let profiles = std::env::var_os("LLBC_EDIT_SOURCE_FIXTURES").unwrap();
    for target in ["host", "wasm32"] {
        replay(
            &std::path::Path::new(&profiles).join(format!("{target}.llbc")),
            false,
        );
    }
}
