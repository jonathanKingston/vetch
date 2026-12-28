//! Original revised Charon input. These controls establish the constructor
//! shape and handler edges, independently of the remaining private bodies.
use super::revised_todo_leaves_fixture::{function_body, read};
use super::*;
use crate::scalar_core::vectors::external_remove::fixed::registration::{
    self as source_plan, Handler,
};
use serde_json::{Value as Json, json};

fn plan(document: &Json, bindings: &[u8]) -> Result<source_plan::Constructor> {
    let source: l::Source = serde_json::from_value(document.clone()).unwrap();
    let hosts = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let records = source_records(
        &source,
        source.translated.pointer_width().unwrap(),
        &hosts,
        true,
    )?;
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("mount"))
        .unwrap();
    registration::check(&source, root, &records, bindings)
}

#[test]
#[ignore = "requires the unchanged revised application and checked host table"]
fn revised_todo_registration() {
    let doc: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let b = read("LLBC_REVISED_TODO_HOSTS");
    let p = plan(&doc, &b).unwrap();
    let name = |id| {
        doc["translated"]["fun_decls"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|slot| slot.get("Ok"))
            .find(|f| f["def_id"] == id)
            .unwrap()["item_meta"]["name"]["Untagged"]["elem"]["Ident"][0]
            .as_str()
            .unwrap()
    };
    assert_eq!(name(p.initial.create), "load");
    assert_eq!(name(p.initial.update), "route");
    assert_eq!(name(p.initial.install), "install");
    assert_eq!(name(p.initial.observe), "apply");
    assert!(!p.initial.flag);
    assert_eq!(p.initial.selector, ".new-todo");
    assert_eq!(name(p.initial.method), "focus");
    assert_eq!(p.initial.lookup, p.lookup);
    assert_eq!(p.selector, ".todoapp");
    let expected = [
        ("submit", "on_submit", "add"),
        ("change", "on_change", "change"),
        ("click", "on_click", "click"),
        ("dblclick", "on_double_click", "begin_edit"),
        ("focusout", "on_focus_out", "finish_edit"),
        ("keydown", "on_key_down", "keyboard"),
        ("hashchange", "on_hash_change", "route"),
    ];
    assert_eq!(p.registrations.len(), expected.len());
    for (site, (text, wrapper, body)) in p.registrations.iter().zip(expected) {
        assert_eq!(name(site.target), wrapper);
        assert_eq!(name(site.host), "dom_event_function");
        assert_eq!(name(site.attach.host), "dom_add_event_listener");
        assert_eq!(site.attach.text, text);
        assert_eq!(site.attach.consume, p.initial.consume);
        assert_eq!(
            site.attach.receiver.map(name),
            (text == "hashchange").then_some("window")
        );
        match site.body {
            Handler::Forward { callee, flag } => {
                assert_eq!(name(callee), body);
                assert_eq!(flag, (text == "focusout").then_some(true));
            }
            Handler::ClearAndObserve {
                update,
                observe,
                flag,
            } => {
                assert_eq!(update, p.initial.update);
                assert_eq!(observe, p.initial.observe);
                assert!(!flag);
                assert_eq!(text, "hashchange");
            }
        }
    }
    // Reusing a genuine item twice must keep the remaining sites in order.
    let mut repeated = doc;
    let rows = function_body(&mut repeated, &["todomvc", "mount"]);
    rows[101]["kind"]["Assign"][1] = rows[77]["kind"]["Assign"][1].clone();
    let same = plan(&repeated, &b).unwrap();
    assert_eq!(same.registrations[0].target, same.registrations[1].target);
    assert_eq!(same.registrations[1].attach.text, "change");
}

#[test]
#[ignore = "requires the unchanged revised application and checked host table"]
fn revised_todo_registration_rejects_substitution() {
    let doc: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let b = read("LLBC_REVISED_TODO_HOSTS");
    for (caller, index, path, value) in [
        (
            "mount",
            18,
            "/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(1),
        ),
        (
            "mount",
            20,
            "/Call/on_unwind/statements/0/kind/Drop/fn_ptr/kind/Fun",
            json!(999999),
        ),
        (
            "mount",
            49,
            "/Call/on_unwind/statements/1/kind/Drop/place/kind/Local",
            json!(2),
        ),
        ("mount", 66, "/Assign/1/Ref/kind", json!("Shared")),
        ("mount", 70, "/Assign/1/Ref/place/kind/Local", json!(15)),
        ("mount", 225, "/Assign/1/Ref/place/kind/Local", json!(68)),
        ("mount", 242, "/Call/call/args/1/Move/kind/Local", json!(69)),
        ("mount", 249, "/Drop/kind", json!("Precise")),
        (
            "listen",
            27,
            "/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(0),
        ),
        ("listen", 29, "/Assign/1/Use/0/Move/kind/Local", json!(6)),
        (
            "listen",
            30,
            "/Call/call/func/Regular/generics/trait_refs",
            json!([]),
        ),
        ("on_click", 3, "/Assign/1/Ref/kind", json!("Shared")),
        (
            "on_submit",
            8,
            "/Call/call/args/1/Move/kind/Local",
            json!(6),
        ),
        (
            "on_hash_change",
            3,
            "/Assign/0/kind/Projection/1/Field/1",
            json!(0),
        ),
        (
            "on_hash_change",
            10,
            "/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
    ] {
        let mut forged = doc.clone();
        let at = function_body(&mut forged, &["todomvc", caller])[index]["kind"]
            .pointer_mut(path)
            .unwrap();
        assert_ne!(*at, value);
        *at = value;
        assert!(
            plan(&forged, &b).is_err(),
            "accepted {caller} {index} {path}"
        );
    }
}

#[test]
#[ignore = "requires the unchanged revised application and checked host table"]
fn revised_todo_registration_install() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let b = read("LLBC_REVISED_TODO_HOSTS");
    let hosts = crate::llbc_host_capabilities::resolve(&source, &b).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("install"))
        .unwrap();
    let lowered = lower_configured(
        &source,
        &[],
        profile,
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[root.def_id],
            hosts: &[],
        },
    )
    .unwrap();
    assert!(lowered.records.storage_plans[&root.def_id].readonly_frame);
    assert!(
        lowered
            .targets
            .imports
            .iter()
            .any(|m| m.exported_name == "dom_query")
    );
    assert!(
        lowered
            .targets
            .imports
            .iter()
            .any(|m| m.exported_name == "dom_html")
    );
    let (program, caps, targets) = lowered.into_artifacts();
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        vec![c::Export {
            name: "install".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
        program.enums,
        caps,
    )
    .unwrap();
    use super::revised_todo_leaves_fixture::data_url;
    let host = data_url(
        r#"
      export function dom_query(id, selector){ trace.push([id,selector]);return incoming(); }
      export function dom_html(id, text){ trace.push([id,text]); }
    "#,
    );
    let imports = targets
        .imports
        .iter()
        .map(|m| backend_js::HostImport {
            capability: m.capability,
            specifier: &host,
            exported_name: &m.exported_name,
        })
        .collect::<Vec<_>>();
    let generate = || backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    let module = generate();
    assert_eq!(module.source(), generate().source());
    let markup = include_str!("../../../browser-rust/todomvc/src/view.rs")
        .split_once("set_inner_html(r##\"")
        .unwrap()
        .1
        .split_once("\"##")
        .unwrap()
        .0;
    let script = r##"
        import assert from "node:assert/strict";
        globalThis.trace=[];
        const {install}=await import(process.argv[1]);
        globalThis.incoming = () => ({ok:41});
        install();
        assert.deepEqual(trace,[[0,"#app"],[41,process.argv[2]]]);
        for(const failure of [{err:{name:"SyntaxError"}},{ok:0}]){
           trace.length=0;
           globalThis.incoming=()=>failure;
           assert.throws(install,{message:"Rust panic"});
           assert.deepEqual(trace,[[0,"#app"]]);
        }
        trace.length=0;
        const error=new Error("query failed");
        globalThis.incoming=()=>{throw error};
        assert.throws(install,e=>e===error);
        assert.deepEqual(trace,[[0,"#app"]]);
    "##;
    assert!(
        std::process::Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                script,
                &data_url(module.source()),
                markup
            ])
            .status()
            .unwrap()
            .success()
    );
}
