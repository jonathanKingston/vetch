use super::*;
use std::fs;

fn input(var: &str) -> Value {
    serde_json::from_slice(&fs::read(std::env::var_os(var).unwrap()).unwrap()).unwrap()
}
fn verify(doc: &Value, target: l::Id) -> Result<Witness> {
    let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
    check(&source, target)
}
fn find(source: &Value, name: &str) -> l::Id {
    source["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|slot| slot.get("Ok"))
        .find(|d| {
            d["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|last| last["Ident"][0] == name)
        })
        .unwrap()["def_id"]
        .as_u64()
        .unwrap() as l::Id
}
#[test]
#[ignore = "requires the exact retained full TodoMVC LLBC"]
fn actual_set_all_preserves_distinct_captures_checked_index_and_setter() {
    let mut doc = input("LLBC_SET_ALL_ACTUAL");
    let result = verify(&doc, 121).unwrap();
    assert_eq!(
        (
            result.model,
            result.task,
            result.vector_field,
            result.item_field
        ),
        (22, 19, 0, 1)
    );
    let sites = [
        result.traversal,
        result.guard_capture,
        result.length,
        result.guard,
        result.index_capture,
        result.index_mut,
        result.element_loan,
        result.read,
        result.inequality,
        result.compare_branch,
        result.write,
        result.mark_changed,
        result.increment,
        result.advance,
        result.backedge,
    ];
    assert_eq!(
        sites.map(|site| site.statement_id),
        [
            2650, 2586, 2592, 2597, 2603, 2614, 2617, 2622, 2625, 2639, 2630, 2632, 2642, 2644,
            2649
        ]
    );
    let block =
        "/translated/fun_decls/121/Ok/body/Structured/body/statements/8/kind/Loop/statements";
    let changed = format!("{block}/35/kind/Switch/branches/0/statements");
    let inherited =
        "/translated/trait_impls/34/Ok/implied_trait_refs/0/skip_binder/Untagged/kind/TraitImpl/id";
    for (path, replacement) in [
        (format!("{block}/12/kind/Switch/data/fallback"), json!(1)),
        (
            format!("{block}/18/kind/Assign/1/Ref/kind"),
            json!("Shared"),
        ),
        (
            format!("{block}/18/kind/Assign/1/Ref/place/kind/Projection/1/Field/1"),
            json!(1),
        ),
        (
            format!("{block}/21/kind/Assign/1/Use/0/Copy/0/kind/Local"),
            json!(3),
        ),
        (
            format!("{block}/24/kind/Call/call/func/Regular/kind/Fun"),
            json!(170),
        ),
        (
            format!("{block}/24/kind/Call/call/func/Regular/generics/regions/0/Body"),
            json!(99),
        ),
        (
            format!("{block}/24/kind/Call/on_unwind/statements/0/kind"),
            json!({"StorageDead":2}),
        ),
        (format!("{block}/34/kind/Assign/1/BinaryOp/0"), json!("Eq")),
        (
            format!("{changed}/3/kind/Assign/1/Use/0/Copy/0/kind/Local"),
            json!(3),
        ),
        (format!("{changed}/5/kind"), json!({"StorageDead":10})),
        (
            format!("{block}/37/kind/Assign/1/BinaryOp/0/Add"),
            json!("Wrap"),
        ),
        (format!("{block}/42/kind/Continue"), json!(1)),
        (inherited.into(), json!(34)),
    ] {
        let old = std::mem::replace(doc.pointer_mut(&path).unwrap(), replacement);
        assert!(verify(&doc, 121).is_err(), "{path}");
        *doc.pointer_mut(&path).unwrap() = old;
    }
    for pair in [(8, 18), (24, 31), (35, 37)] {
        doc.pointer_mut(block)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
        assert!(verify(&doc, 121).is_err(), "{pair:?}");
        doc.pointer_mut(block)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
    }
}

#[test]
#[ignore = "requires pinned fresh host or wasm32 LLBC"]
fn fresh_set_all_has_the_same_source_effect_dependencies() {
    let doc = input("LLBC_SET_ALL_FIXTURE");
    let root = find(&doc, "set_all");
    let result = verify(&doc, root).unwrap();
    assert_eq!((result.vector_field, result.item_field), (0, 1));
    assert!(result.guard_capture.position < result.length.position);
    assert!(result.length.position < result.index_capture.position);
    assert!(result.index_mut.position < result.read.position);
    assert!(result.compare_branch.position < result.increment.position);
}
