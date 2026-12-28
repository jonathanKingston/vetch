use super::*;
use llbc_emit_js::llbc_host_capabilities;
use std::fs;

const FRESH: &[u8] = br#"{
    "imports":{
        "dom_checked":["./fixture.mjs","dom_checked"],
        "dom_get_id":["./fixture.mjs","dom_get_id"],
        "dom_closest":["./fixture.mjs","dom_closest"]
    },
    "host_signatures":{
        "dom_checked":[["u32"],"bool"],
        "dom_get_id":[["u32"],"u32"],
        "dom_closest":[["u32","text"],"u32"]
    }
}"#;

fn document(var: &str) -> Value {
    serde_json::from_slice(&fs::read(std::env::var_os(var).unwrap()).unwrap()).unwrap()
}
fn find(source: &l::Source, name: &str, predicate: impl Fn(&l::Declaration) -> bool) -> l::Id {
    let mut declarations = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
            && predicate(d)
    });
    let id = declarations.next().unwrap().def_id;
    assert!(declarations.next().is_none(), "{name}");
    id
}
fn verify(doc: &Value, bindings: &[u8], click: bool) -> Result<Option<(Change, Click)>> {
    let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
    let library_source = serde_json::from_value(doc.clone()).unwrap();
    let option = l::option_schema::identify(&source)?;
    let mut records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| Some(d.def_id) == option),
        owned_text: Intrinsics::identify(&source)?,
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        shared_profile: Some(source.translated.pointer_width()?),
        host_regions: llbc_host_capabilities::resolve(&library_source, bindings)?
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    let named = |n| find(&source, n, |_| true);
    let for_change = find(&source, "change", |d| {
        d.signature["inputs"]
            .as_array()
            .is_some_and(|v| v.len() == 2)
    });
    let id_change = find(&source, "change", |d| {
        d.signature["inputs"]
            .as_array()
            .is_some_and(|v| v.len() == 3)
    });
    let closest = named("closest");
    let checked = named("checked");
    let tag_id = named("id");
    for method in [closest, checked, tag_id] {
        records
            .readonly_host_leaves
            .insert(method, leaf(&source, &records, method)?);
    }
    let callee = declared(&source, for_change)?;
    let nominal_slot = |n: usize| nominal(&callee.signature["inputs"][n]["Untagged"]["Ref"][1]);
    let auth = Authority {
        caller: for_change,
        app: nominal_slot(0)?,
        event: nominal_slot(1)?,
        model_field: 0,
        closest,
        matches: named("matches"),
        target: named("target_id"),
        apply: named("apply"),
        id_change,
        primary: named("set_all"),
        by_id: named("toggle"),
    };
    let click_auth = Authority {
        caller: named("click"),
        primary: named("clear_completed"),
        by_id: find(&source, "remove", |d| {
            d.signature["inputs"]
                .as_array()
                .is_some_and(|v| v.len() == 2)
        }),
        ..auth
    };
    if click {
        check_click(&source, &records, click_auth)?;
        return Ok(None);
    }
    Ok(Some((
        check_change(&source, &records, auth, checked)?,
        check_click(&source, &records, click_auth)?,
    )))
}

#[test]
#[ignore = "requires the retained full TodoMVC LLBC and its authorized DOM table"]
fn original_change_and_click_preserve_selector_priority_and_live_capture_order() {
    let mut input = document("LLBC_CHANGE_CLICK_ACTUAL");
    let bindings = fs::read(std::env::var_os("LLBC_CHANGE_CLICK_BINDINGS").unwrap()).unwrap();
    let (change, click) = verify(&input, &bindings, false).unwrap().unwrap();
    assert_eq!(
        (
            change.closest.selector.as_str(),
            change.one.selected.selector.as_str()
        ),
        (".toggle-all", ".toggle")
    );
    assert_eq!(
        (
            click.matches.selector.as_str(),
            click.destroy.selected.selector.as_str()
        ),
        (".clear-completed", ".destroy")
    );
    assert_eq!(change.one.target_selector, "li[data-id]");
    assert_eq!(click.destroy.target_selector, "li[data-id]");
    assert_eq!(
        [
            change.closest.call.site,
            change.all.capture,
            change.checked.site,
            change.all.mutation.site,
            change.all.apply.site,
            change.one.selected.call.site,
            change.one.target.site,
            change.one.on_some.capture,
            change.one.on_some.mutation.site,
            change.one.on_some.apply.site
        ],
        [383, 393, 403, 410, 425, 458, 471, 480, 489, 508]
    );
    assert_eq!(
        [
            click.matches.call.site,
            click.clear.capture,
            click.clear.mutation.site,
            click.clear.apply.site,
            click.destroy.selected.call.site,
            click.destroy.target.site,
            click.destroy.on_some.capture,
            click.destroy.on_some.mutation.site,
            click.destroy.on_some.apply.site
        ],
        [541, 631, 637, 650, 558, 570, 579, 587, 605]
    );
    let change = "/translated/fun_decls/104/Ok/body/Structured/body/statements";
    let all = format!("{change}/11/kind/Switch/branches/1/statements");
    let toggle = format!("{change}/22/kind/Switch/branches/0/statements");
    let click = "/translated/fun_decls/105/Ok/body/Structured/body/statements";
    let destroy = format!("{click}/9/kind/Switch/branches/1/statements");
    for (path, replacement, click) in [
        (
            format!("{all}/5/kind/Assign/1/Ref/kind"),
            json!("Shared"),
            false,
        ),
        (
            format!("{all}/10/kind/Call/call/func/Regular/kind/Fun"),
            json!(64),
            false,
        ),
        (
            format!("{all}/12/kind/Call/call/args/1/Move/kind/Local"),
            json!(8),
            false,
        ),
        (
            format!("{all}/22/kind/Call/on_unwind/statements/2/kind"),
            json!("Return"),
            false,
        ),
        (
            format!(
                "{toggle}/9/kind/Switch/branches/0/statements/0/kind/Assign/1/Use/0/Const/Untagged/kind/Bool"
            ),
            json!(true),
            false,
        ),
        (
            format!(
                "{toggle}/9/kind/Switch/branches/1/statements/8/kind/Call/call/func/Regular/kind/Fun"
            ),
            json!(117),
            false,
        ),
        (
            format!("{toggle}/16/kind/Assign/1/Use/0/Copy/0/kind/Local"),
            json!(16),
            false,
        ),
        (
            format!("{click}/9/kind/Switch/data/fallback"),
            json!(1),
            true,
        ),
        (
            format!("{destroy}/10/kind/Call/call/func/Regular/kind/Fun"),
            json!(101),
            true,
        ),
        (
            format!(
                "{destroy}/11/kind/Switch/branches/0/statements/14/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local"
            ),
            json!(2),
            true,
        ),
        (
            format!("{click}/18/kind/Call/call/func/Regular/kind/Fun"),
            json!(116),
            true,
        ),
        (
            format!("{click}/27/kind/Call/call/args/1/Move/kind/Local"),
            json!(3),
            true,
        ),
    ] {
        let old = std::mem::replace(input.pointer_mut(&path).unwrap(), replacement);
        assert!(verify(&input, &bindings, click).is_err(), "{path}");
        *input.pointer_mut(&path).unwrap() = old;
    }
    for (block, a, b, click) in [
        (&all, 5, 10, false),
        (&toggle, 7, 17, false),
        (&destroy, 10, 11, true),
    ] {
        input
            .pointer_mut(block)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(a, b);
        assert!(verify(&input, &bindings, click).is_err(), "{block} {a} {b}");
        input
            .pointer_mut(block)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(a, b);
    }
}

#[test]
#[ignore = "requires the pinned fresh aarch64 or wasm32 LLBC fixture"]
fn fresh_change_click_keeps_the_same_qualified_branch_dependencies() {
    let input = document("LLBC_CHANGE_CLICK_FIXTURE");
    let (change, click) = verify(&input, FRESH, false).unwrap().unwrap();
    assert_eq!(change.one.target_selector, "li[data-id]");
    assert_eq!(click.destroy.selected.selector, ".destroy");
    assert!(change.all.capture < change.checked.site);
    assert!(change.checked.site < change.all.mutation.site);
    assert!(change.all.mutation.site < change.all.apply.site);
    assert!(click.destroy.target.site < click.destroy.on_some.capture);
}
