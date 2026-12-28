use super::*;
use llbc_emit_js::llbc_host_capabilities;
use std::fs;

fn source(env: &str) -> Value {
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

fn check_document(input: &Value, bindings: &[u8]) -> Result<Sites> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let library_source = serde_json::from_value(input.clone()).unwrap();
    let records = RecordContext {
        owned_text: Intrinsics::identify(&source)?,
        host_regions: llbc_host_capabilities::resolve(&library_source, bindings)?
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        enums: fieldless_enums::Enums::identify(&source),
        ..RecordContext::default()
    };
    check(
        &source,
        named(&source, "on_event"),
        6,
        Targets {
            route: named(&source, "route"),
            render: named(&source, "apply"),
            setter: named(&source, "set_filter"),
        },
        &records,
    )
}

#[test]
#[ignore = "requires retained actual TodoMVC LLBC and checked DOM bindings"]
fn original_hashchange_checks_clear_capture_order_comparisons_and_setter() {
    let mut document = source("LLBC_HASHCHANGE_ACTUAL");
    let bindings = fs::read(std::env::var_os("LLBC_HASHCHANGE_BINDINGS").unwrap()).unwrap();
    assert_eq!(
        check_document(&document, &bindings),
        Ok(Sites {
            arm: 6,
            clear_field: 1,
            model_field: 0,
            clear: 1832,
            capture: 1837,
            route: 1845,
            render: 1858,
            routing: Route {
                enum_type: 20,
                producer_host: 49,
                comparison_hosts: [50, 50],
                filter: 2,
                write: 2233,
                labels: ["#/active".into(), "#/completed".into()],
                values: [1, 2, 0],
                comparisons: [31, 53],
            },
        })
    );
    let selected = "/translated/fun_decls/110/Ok/body/Structured/body/statements/16/kind/Switch/branches/6/statements";
    let route = "/translated/fun_decls/99/Ok/body/Structured/body/statements";
    let setter = "/translated/fun_decls/118/Ok/body/Structured/body/statements";
    for (path, value) in [
        (
            format!("{selected}/1/kind/Assign/1/Aggregate/0/Adt/1"),
            json!(1),
        ),
        (
            format!("{selected}/2/kind/Assign/0/kind/Projection/1/Field/1"),
            json!(0),
        ),
        (
            format!("{selected}/7/kind/Assign/1/Ref/kind"),
            json!("Shared"),
        ),
        (
            format!("{selected}/8/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local"),
            json!(1),
        ),
        (
            format!("{selected}/9/kind/Call/on_unwind/statements/0/kind"),
            json!({"StorageDead":1}),
        ),
        (
            format!("{selected}/16/kind/Call/call/args/1/Const/Untagged/kind/Bool"),
            json!(true),
        ),
        (format!("{route}/19/kind/Switch/data/fallback"), json!(1)),
        (
            format!(
                "{route}/19/kind/Switch/branches/1/statements/10/kind/Call/call/func/Regular/kind/Fun"
            ),
            json!(23),
        ),
        (
            format!("{route}/27/kind/Call/on_unwind/statements/0/kind/Drop/place/kind/Local"),
            json!(3),
        ),
        (
            format!("{setter}/3/kind/Assign/0/kind/Projection/1/Field/1"),
            json!(1),
        ),
        (
            format!("{setter}/2/kind/Assign/1/Use/0/Copy/1/Untagged/kind/TraitImpl/id"),
            json!(6),
        ),
    ] {
        let old = std::mem::replace(document.pointer_mut(&path).unwrap(), value);
        assert!(check_document(&document, &bindings).is_err(), "{path}");
        *document.pointer_mut(&path).unwrap() = old;
    }
    for pair in [(2, 7), (9, 16)] {
        document
            .pointer_mut(selected)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
        assert!(check_document(&document, &bindings).is_err(), "{pair:?}");
        document
            .pointer_mut(selected)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
    }
}

const FIXTURE: &[u8] = br#"{
    "imports": {
        "get_owned_text": ["./fixture-host.mjs","get_owned_text"],
        "equal_text": ["./fixture-host.mjs","equal_text"]
    },
    "host_signatures": {
        "get_owned_text": [[], "text"],
        "equal_text": [["text","text"],"bool"]
    }
}"#;

#[test]
#[ignore = "requires pinned Charon extraction of the route-dispatch fixture"]
fn fresh_hashchange_window_is_independent_of_nominal_ids() {
    let document = source("LLBC_HASHCHANGE_FIXTURE");
    let sites = check_document(&document, FIXTURE).unwrap();
    assert_eq!((sites.arm, sites.clear_field, sites.model_field), (1, 1, 0));
    assert_eq!(sites.routing.filter, 1);
    assert_eq!(sites.routing.labels, ["#/active", "#/completed"]);
    assert_eq!(sites.routing.values, [1, 2, 0]);
}
