use super::*;
use llbc_emit_js::llbc_host_capabilities;
use std::{fs, path::Path};

const FIXTURE_BINDINGS: &[u8] = br#"{
    "imports": {
        "get_owned_text": ["./fixture-host.mjs", "get_owned_text"],
        "equal_text": ["./fixture-host.mjs", "equal_text"],
        "other_text_callback": ["./fixture-host.mjs", "other_text_callback"]
    },
    "host_signatures": {
        "get_owned_text": [[], "text"],
        "equal_text": [["text", "text"], "bool"],
        "other_text_callback": [["text", "text"], "bool"]
    }
}"#;

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}
fn named<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}
fn function<'a>(doc: &'a mut Value, name: &str) -> &'a mut Value {
    doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| {
            d["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()
}
fn records<'a>(source: &'a l::Source, input: &Value, bindings: &[u8]) -> RecordContext<'a> {
    // The legacy binary has its own LLBC decoder. Resolve authorization using
    // the shared library against the same original JSON.
    let library_source = serde_json::from_value(input.clone()).unwrap();
    RecordContext {
        owned_text: Intrinsics::identify(source).unwrap(),
        host_regions: llbc_host_capabilities::resolve(&library_source, bindings)
            .unwrap()
            .into_iter()
            .map(|role| (role.declaration, role.readonly_regions))
            .collect(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        enums: crate::scalar_core::fieldless_enums::Enums::identify(source),
        ..RecordContext::default()
    }
}

fn roles(actual: bool, source: &l::Source) -> (Role, Role) {
    let map = |local, host| Role {
        source: named(source, local).def_id,
        host: named(source, host).def_id,
    };
    if actual {
        (map("hash", "dom_hash"), map("text_eq", "dom_text_eq"))
    } else {
        (
            map("read_owned", "get_owned_text"),
            map("same_text", "equal_text"),
        )
    }
}
fn visit<'body>(block: &'body l::Block, callback: &mut impl FnMut(&'body l::Statement)) {
    for statement in &block.statements {
        callback(statement);
        if let l::StatementKind::Switch(choice) = &statement.kind {
            for branch in &choice.branches {
                visit(branch, callback);
            }
        }
    }
}
fn verify(input: &Value, bindings: &[u8], actual: bool) -> Result<(usize, usize, usize)> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let records = records(&source, input, bindings);
    let (producer, comparison) = roles(actual, &source);
    let declaration = named(&source, if actual { "route" } else { "select_route" });
    let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone()).unwrap()
    else {
        panic!("expected original structured source");
    };
    let contract = if actual {
        let discovered = Contract::discover(&source, &body, &records)?
            .ok_or("missing owned text scope in original route")?;
        assert_eq!(
            (discovered.producer.source, discovered.producer.host),
            (producer.source, producer.host)
        );
        assert_eq!(
            (discovered.comparison.source, discovered.comparison.host),
            (comparison.source, comparison.host)
        );
        discovered
    } else {
        Contract::verify_roles(&source, &records, producer, comparison)?
    };
    let witnessed = contract.verify_body(
        &body,
        &declaration.body,
        &records,
        &vectors::index::Plan::default(),
    )?;
    let mut drops = 0;
    let mut cleanup = 0;
    let mut comparisons = 0;
    visit(&body.body, &mut |statement| {
        if witnessed.allows_drop(statement) {
            drops += 1;
        }
        if let l::StatementKind::Call(call) = &statement.kind {
            cleanup += usize::from(witnessed.allows_unwind(call));
            comparisons += usize::from(witnessed.allows_comparison(call));
        }
    });
    Ok((
        witnessed.text_views().host_comparisons.len(),
        drops,
        cleanup,
    ))
}

fn call(node: &mut Value, id: u64) -> Option<&mut Value> {
    let rows = node["statements"].as_array_mut()?;
    for statement in rows {
        let kind = &mut statement["kind"];
        if kind
            .pointer("/Call/call/func/Regular/kind/Fun")
            .and_then(Value::as_u64)
            == Some(id)
        {
            return kind.get_mut("Call");
        }
        if let Some(arms) = kind
            .pointer_mut("/Switch/branches")
            .and_then(Value::as_array_mut)
        {
            for arm in arms {
                if let Some(found) = call(arm, id) {
                    return Some(found);
                }
            }
        }
    }
    None
}

#[test]
#[ignore = "requires pinned Charon fixtures and the original browser LLBC"]
fn original_and_fixture_owned_host_text_scopes() {
    let actual = read(std::env::var_os("LLBC_ROUTE_TEXT_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_ROUTE_TEXT_BINDINGS").unwrap()).unwrap();
    assert_eq!(verify(&actual, &bindings, true), Ok((2, 1, 4)));
    let fixtures = std::path::PathBuf::from(std::env::var_os("LLBC_ROUTE_TEXT_FIXTURES").unwrap());
    for name in ["host", "wasm32"] {
        let doc = read(fixtures.join(format!("{name}.llbc")));
        assert_eq!(verify(&doc, FIXTURE_BINDINGS, false), Ok((2, 1, 3)));
        let mut original = doc.clone();
        let compare = function(&mut original, "same_text")["def_id"]
            .as_u64()
            .unwrap();
        let other = function(&mut original, "other_text")["def_id"]
            .as_u64()
            .unwrap();
        let other_host = function(&mut original, "other_text_callback")["def_id"]
            .as_u64()
            .unwrap();
        let eq_host = function(&mut original, "equal_text")["def_id"]
            .as_u64()
            .unwrap();
        let edit = |operation: &dyn Fn(&mut Value), reason| {
            let mut changed = doc.clone();
            operation(&mut changed);
            assert_ne!(changed, doc);
            assert_eq!(
                verify(&changed, FIXTURE_BINDINGS, false).unwrap_err(),
                reason
            );
        };
        edit(
            &|changed| {
                let rows = &mut function(changed, "same_text")["body"]["Structured"]["body"];
                call(rows, eq_host).unwrap()["call"]["func"]["Regular"]["kind"]["Fun"] =
                    json!(other_host);
            },
            "text role requires an exact single host forwarding call",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                call(rows, compare).unwrap()["call"]["func"]["Regular"]["kind"]["Fun"] =
                    json!(other);
            },
            "String view must be consumed in its local readonly scope",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                call(rows, compare).unwrap()["call"]["args"]
                    .as_array_mut()
                    .unwrap()
                    .swap(0, 1);
            },
            "host text comparison requires the owned view followed by a promoted literal",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                call(rows, compare).unwrap()["call"]["func"]["Regular"]["generics"]["regions"][0] =
                    json!({"Body":9999});
            },
            "host text comparison requires a scoped Boolean call",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                call(rows, compare).unwrap()["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(0);
            },
            "missing original owned String cleanup",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                call(rows, compare).unwrap()["on_unwind"]["statements"][0]["kind"]["Drop"]["kind"] =
                    json!("Precise");
            },
            "owned String requires exact generated conditional drop glue",
        );
        edit(
            &|changed| {
                let rows = &mut function(changed, "select_route")["body"]["Structured"]["body"];
                let end=call(rows,compare).unwrap()["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]["statements"].as_array_mut().unwrap().last_mut().unwrap();
                end["kind"] = json!("Return");
            },
            "owned String nested cleanup requires the original panic-in-cleanup",
        );
    }
}

mod backend;
