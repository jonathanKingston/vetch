use crate::{
    llbc as l,
    llbc_unit::{revised_todo_leaves_fixture::read, source_records},
    scalar_core::owned_text::projected_mut::hash_change::apply,
};
#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn revised_renderer() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let approved =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let records = source_records(
        &source,
        source.translated.pointer_width().unwrap(),
        &approved,
        true,
    )
    .unwrap();
    // The real caller and receiver are identified through registration.
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let mount = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("mount"))
        .unwrap();
    let constructor =
        crate::llbc_unit::registration::check(&source, mount, &records, &bindings).unwrap();
    let caller = constructor.initial.observe;
    let app = constructor.state;
    let sites = apply::delegated(&source, caller, app).unwrap();
    let d = super::Graph::new(&source)
        .unwrap()
        .get(sites.renderer)
        .unwrap();
    let plan =
        crate::llbc_unit::external::Renderer::check(&source, caller, app, &records, &approved)
            .unwrap();
    let graph = &plan.source;
    let calls = plan.consumers;
    use crate::llbc_unit::{PrivateDependencies, lower_configured};
    let mut ids = plan.callees().to_vec();
    // An isolated renderer has no mount root to enroll Model, Task and Filter.
    ids.push(graph.view.declaration().def_id);
    let generate = || {
        let unit = lower_configured(
            &source,
            &[],
            source.translated.pointer_width().unwrap(),
            &approved,
            true,
            None,
            PrivateDependencies {
                callees: &ids,
                hosts: &plan.hosts(),
            },
        )
        .unwrap();
        assert!(plan.callees().iter().all(|id| unit.calls.contains_key(id)));
        assert!(
            plan.hosts()
                .iter()
                .all(|id| unit.records.host_signatures.contains_key(id))
        );

        super::fixture::emit(&plan, unit)
    };
    assert_ne!(calls.found, calls.done);
    assert_eq!(plan.declaration(), sites.renderer);
    let generated = generate();
    assert_eq!(generated.as_bytes(), generate().as_bytes());
    assert!(generated.contains("as render_fixture"));
    if let Some(dir) = std::env::var_os("RENDER_BUILD") {
        std::fs::write(std::path::PathBuf::from(dir).join("render.mjs"), generated).unwrap();
    }
    assert_eq!(graph.rows.update.scroll.as_ref().unwrap().1, [0, 4, 0, 0]);
    assert_eq!(
        graph.rows.update.child.missing_message,
        "Missing TodoMVC child"
    );
    assert_eq!(
        graph.header.required.missing_message,
        "Missing TodoMVC element"
    );
    assert!(
        crate::llbc_unit::external::event_source::check_renderer(&source, d, &records, &approved)
            .is_err()
    );
}

// Keep declaration discovery by name confined to the extraction fixture.
fn refuses(target: &str, mutate: impl FnOnce(&mut Vec<serde_json::Value>)) {
    use crate::llbc_unit::revised_todo_leaves_fixture::function_body;
    reject(target, |input| {
        mutate(function_body(input, &["todomvc", "view", target]))
    });
}
fn reject(target: &str, mutate: impl FnOnce(&mut serde_json::Value)) {
    let mut input = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    mutate(&mut input);
    let source: l::Source = serde_json::from_value(input).unwrap();
    let approved =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let records = source_records(
        &source,
        source.translated.pointer_width().unwrap(),
        &approved,
        true,
    )
    .unwrap();
    let d = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("render"))
        .unwrap();
    assert!(
        super::check_graph(&source, d, &records, &approved).is_err(),
        "accepted mutated {target}"
    );
}

#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn refuses_changed_result_flow_and_cleanup() {
    use serde_json::json;
    refuses("select_filter", |s| s.swap(22, 26));
    refuses("select_filter", |s| {
        s[26]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["generics"]
            ["regions"][0] = json!({"Body":99999})
    });
    refuses("required", |s| {
        s[7]["kind"]["Call"]["call"]["args"][0]["Move"]["kind"]["Local"] = json!(2)
    });
    refuses("required", |s| {
        s[7]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["place"]["kind"]["Local"] =
            json!(0)
    });
}

#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn rejects_broken_row_effects() {
    use serde_json::json;
    refuses("new_row", |s| {
        s[15]["kind"]["Drop"]["kind"] = json!("Unconditional")
    });
    refuses("child", |s| {
        s[7]["kind"]["Call"]["call"]["args"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1)
    });
    refuses("reconcile_row", |s| s.swap(19, 32));
    refuses("update_row", |s| s.swap(119, 125));
    refuses("update_row", |s| s.swap(134, 146));
    refuses("update_row", |s| s.swap(146, 149));
    refuses("update_row", |s| {
        s[129]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Shared")
    });
    refuses("update_row", |s| {
        s[131]["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] = json!(99)
    });
    refuses("update_row", |s| {
        s[138]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Local"] = json!(34)
    });
}

// Exercise the method bodies whose argument packing and cleanup would
// otherwise disappear into the renderer's primitive calls.
#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn refuses_wrong_method_provenance_and_cleanup() {
    use serde_json::json;
    let change = |method: &str, position: usize, path: &str, value: serde_json::Value| {
        reject(method, |input| {
            let mut decls = input["translated"]["fun_decls"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .filter_map(|slot| slot.get_mut("Ok"))
                .filter(|d| {
                    d["src"].get("InherentImpl").is_some()
                        && d["item_meta"]["name"]
                            .pointer("/Untagged/elem")
                            .is_some_and(|n| n["Ident"][0] == method)
                });
            let d = decls.next().unwrap();
            assert!(decls.next().is_none());
            let row = &mut d["body"]["Structured"]["body"]["statements"][position]["kind"];
            let target = row.pointer_mut(path).unwrap();
            assert_ne!(*target, value);
            *target = value;
        });
    };
    change(
        "query_selector",
        9,
        "/Switch/branches/1/statements/5/kind/Drop/on_unwind/statements/0/kind/Drop/place/kind/Local",
        json!(10),
    );
    change(
        "query_selector",
        9,
        "/Switch/branches/0/statements/7/kind/Assign/1/Aggregate/0/Adt/1",
        json!(1),
    );
    change(
        "insert_before",
        7,
        "/Call/call/args/2/Move/kind/Local",
        json!(5),
    );
    change(
        "set_block",
        5,
        "/Assign/1/UnaryOp/0/Cast/Scalar/Integer/Unsigned",
        json!("U8"),
    );
    change(
        "scroll_into_view_with_scroll_into_view_options",
        12,
        "/Call/call/args/2/Move/kind/Local",
        json!(5),
    );
}
