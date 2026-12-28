use super::*;

fn revised() -> (l::Source, Vec<u8>) {
    let read = |key| std::fs::read(std::env::var_os(key).unwrap()).unwrap();
    (
        serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap(),
        read("LLBC_REVISED_TODO_HOSTS"),
    )
}

fn named(source: &l::Source, name: &str) -> Id {
    let mut found = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    });
    let id = found.next().unwrap().def_id;
    assert!(found.next().is_none());
    id
}

#[test]
#[ignore = "requires the unchanged revised TodoMVC LLBC and checked bindings"]
fn revised_routes() {
    let (source, bindings) = revised();
    let callbacks = resolve(&source, &bindings).unwrap();
    let expected = [
        "on_submit",
        "on_change",
        "on_click",
        "on_double_click",
        "on_focus_out",
        "on_key_down",
        "on_hash_change",
    ];
    assert_eq!(callbacks.state_export, named(&source, "mount"));
    assert_eq!(callbacks.sites.len(), expected.len());
    let host = named(&source, "dom_event_function");
    let listen = named(&source, "listen");
    let event = named(&source, "event_function");
    let app = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("App"))
        .unwrap();
    assert_eq!(callbacks.state_type, app.def_id);
    for (index, (site, name)) in callbacks.sites.iter().zip(expected).enumerate() {
        assert_eq!(site.target, named(&source, name));
        assert_eq!(site.host, host);
        let mut path = vec![];
        if index < 6 {
            path.push(Transfer {
                caller: callbacks.state_export,
                assignment: 77 + index * 24,
                input: None,
                temporary: 28 + index * 8,
                callee: listen,
                argument: 3,
                destination: 21 + index * 8,
            });
            path.push(Transfer {
                caller: listen,
                assignment: 3,
                input: Some(4),
                temporary: 6,
                callee: event,
                argument: 0,
                destination: 5,
            });
        } else {
            path.push(Transfer {
                caller: callbacks.state_export,
                assignment: 209,
                input: None,
                temporary: 70,
                callee: event,
                argument: 0,
                destination: 69,
            });
        }
        path.push(Transfer {
            caller: event,
            assignment: 2,
            input: Some(1),
            temporary: 2,
            callee: host,
            argument: 0,
            destination: 0,
        });
        assert_eq!(site.transfers, path);
    }
}

#[test]
#[ignore = "requires Charon extraction of tools/host_callbacks.rs"]
fn independent_event_and_timer() {
    let source = serde_json::from_slice(
        &std::fs::read(std::env::var_os("LLBC_HOST_CALLBACKS").unwrap()).unwrap(),
    )
    .unwrap();
    let bindings = json!({
        "callback_state":"mount",
        "imports":{"host_event_function":["./host.mjs","host_event_function"],"host_timer_function":["./host.mjs","host_timer_function"]},
        "host_signatures":{"host_event_function":[["fn(&mut state,{raw:u32})"],"{raw:u32}"],"host_timer_function":[["fn(&mut state)"],"{raw:u32}"]}
    });
    let callbacks = resolve(&source, &serde_json::to_vec(&bindings).unwrap()).unwrap();
    let routes: Vec<_> = callbacks
        .sites
        .iter()
        .map(|s| (s.target, s.host, s.transfers.len()))
        .collect();
    assert_eq!(
        routes,
        [
            (
                named(&source, "on_click"),
                named(&source, "host_event_function"),
                2
            ),
            (
                named(&source, "on_tick"),
                named(&source, "host_timer_function"),
                1
            )
        ]
    );
}

// All edits below are in memory and are undone between cases. Keep the
// complete source and authorized table in play, including unrelated hosts.
fn declaration(source: &mut l::Source, id: Id) -> &mut l::Declaration {
    source
        .translated
        .fun_decls
        .iter_mut()
        .flatten()
        .find(|d| d.def_id == id)
        .unwrap()
}

fn statements(source: &mut l::Source, id: Id) -> &mut Vec<Value> {
    declaration(source, id).body["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

#[test]
#[ignore = "requires the unchanged revised TodoMVC LLBC and checked bindings"]
fn revised_rejects_broken_transfers() {
    let (mut source, bindings) = revised();
    let root = named(&source, "mount");
    let listen = named(&source, "listen");
    let wrapper = named(&source, "event_function");
    let other = named(&source, "on_click");
    let timer = named(&source, "dom_timer_function");
    let limit = declaration(&mut source, root).body["Structured"]["bound_body_regions"].clone();
    let original = resolve(&source, &bindings).unwrap();
    let regular = "/Call/call/func/Regular/kind/Fun";
    let item = "/Assign/1/UnaryOp/1/Const/Untagged";
    for (function, pos, path, change) in [
        (root, 77, "/Assign/1/UnaryOp/0/Cast", json!("Not")),
        (root, 77, "/Assign/0/kind/Local", json!(36)),
        (
            root,
            77,
            "/Assign/0/ty/Untagged/FnPtr/outlives",
            json!([null]),
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/kind/FnDef/kind/Fun",
            json!(other),
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/ty/Untagged/FnDef/skip_binder/kind/Fun",
            json!(other),
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/ty/Untagged/FnDef/skip_binder/generics/regions/0/Var/Bound",
            json!([1, 0]),
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/ty/Untagged/FnDef/regions/0/late_bound",
            json!(true),
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/kind/FnDef/generics/regions/0/Body",
            limit,
        ),
        (
            root,
            77,
            "/Assign/1/UnaryOp/1/Const/Untagged/kind/FnDef/generics/types",
            json!([null]),
        ),
        (root, 78, "/Call/call/args/3/Move/kind/Local", json!(36)),
        (
            root,
            78,
            "/Call/call/func/Regular/generics/regions",
            json!([]),
        ),
        (root, 78, "/Call/call/safety", json!("Unsafe")),
        (
            root,
            78,
            "/Call/on_unwind/statements/1/kind",
            json!("Return"),
        ),
        (
            root,
            78,
            "/Call/on_unwind/statements/0/kind/Drop/fn_ptr/kind/Fun",
            json!(other),
        ),
        (root, 79, "/StorageDead", json!(36)),
        (root, 210, regular, json!(listen)),
        (
            root,
            210,
            "/Call/on_unwind/statements",
            json!([{"kind":"UnwindResume"}]),
        ),
        (listen, 3, "/Assign/1/Use/0/Copy/0/kind/Local", json!(6)),
        (
            listen,
            3,
            "/Assign/1/Use/0/Copy/1/Untagged/trait_decl_ref/id",
            json!(99999),
        ),
        (listen, 3, "/Assign/1/Use/1", json!("No")),
        (
            listen,
            3,
            "/Assign/1/Use/0/Copy/1/Untagged/kind/BuiltinOrAuto/parent_trait_refs/0/skip_binder/Untagged/kind/TraitImpl/id",
            json!(99999),
        ),
        (
            listen,
            3,
            "/Assign/1/Use/0/Copy/1/Untagged/kind/BuiltinOrAuto/parent_trait_refs/0/skip_binder/Untagged/kind/TraitImpl/generics/regions/0",
            json!({"Body":99999}),
        ),
        (
            listen,
            3,
            "/Assign/1/Use/0/Copy/1/Untagged/kind/BuiltinOrAuto/parent_trait_refs/0/skip_binder/Untagged/kind/TraitImpl/generics/types/0",
            json!({"Untagged":"Never"}),
        ),
        (
            listen,
            4,
            "/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (
            wrapper,
            2,
            "/Assign/1/Use/0/Copy/1/Untagged/kind/BuiltinOrAuto/parent_trait_refs",
            json!([]),
        ),
        (wrapper, 3, regular, json!(wrapper)),
        (wrapper, 3, regular, json!(timer)),
        (wrapper, 3, "/Call/dest/kind/Local", json!(1)),
        (
            wrapper,
            3,
            "/Call/call/args/0/Move/ty/Untagged/FnPtr/regions/0/index",
            json!(1),
        ),
    ] {
        let replace = |s: &mut l::Source, value| {
            std::mem::replace(
                statements(s, function)[pos]["kind"]
                    .pointer_mut(path)
                    .unwrap(),
                value,
            )
        };
        let old = replace(&mut source, change);
        assert!(
            resolve(&source, &bindings).is_err(),
            "accepted {function} statement {pos} {path}"
        );
        replace(&mut source, old);
    }

    // Extra reads after the move must fail even with a forged non-pointer type.
    let body = statements(&mut source, root);
    let mut extra = body[212].clone();
    extra["kind"]["Borrowck"]["FakeRead"]["kind"]["Local"] = json!(28);
    body.insert(80, extra);
    assert!(resolve(&source, &bindings).is_err());
    statements(&mut source, root).remove(80);
    assert_eq!(resolve(&source, &bindings).unwrap(), original);

    // A genuine source change moves both item IDs together. It is a different
    // witness, even though the host, helper, type and copy sites are identical.
    let constant = statements(&mut source, root)[77]["kind"]
        .pointer_mut(item)
        .unwrap();
    constant["kind"]["FnDef"]["kind"]["Fun"] = json!(other);
    constant["ty"]["Untagged"]["FnDef"]["skip_binder"]["kind"]["Fun"] = json!(other);
    let mut changed = original;
    changed.sites[0].target = other;
    assert_eq!(resolve(&source, &bindings).unwrap(), changed);
}

#[test]
#[ignore = "requires the unchanged revised TodoMVC LLBC and checked bindings"]
fn revised_rejects_wrong_targets() {
    let (mut source, bindings) = revised();
    let submit = named(&source, "on_submit");
    let wrapper = named(&source, "event_function");
    let root = named(&source, "mount");
    let event = declaration(&mut source, submit).signature["inputs"][1].clone();
    let function = declaration(&mut source, wrapper).signature["output"].clone();
    assert_ne!(event, function);
    // Event and Function both have the authorized {raw:u32} wire shape.
    // Change the target consistently, leaving the pointer annotation intact.
    let d = declaration(&mut source, submit);
    d.signature["inputs"][1] = function.clone();
    d.body["Structured"]["locals"]["locals"][2]["ty"] = function;
    llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    assert_eq!(
        resolve(&source, &bindings).unwrap_err(),
        "named callback target differs from its checked pointer signature"
    );
    let d = declaration(&mut source, submit);
    d.signature["inputs"][1] = event.clone();
    d.body["Structured"]["locals"]["locals"][2]["ty"] = event;

    for (name, path, change) in [
        ("on_submit", "/is_unsafe", json!(true)),
        ("on_change", "/abi", json!("C")),
        ("on_click", "/is_variadic", json!(true)),
        (
            "on_double_click",
            "/inputs/0/Untagged/Ref/0",
            json!({"Var":{"Free":1}}),
        ),
        ("on_focus_out", "/inputs/0/Untagged/Ref/2", json!("Shared")),
        (
            "on_key_down",
            "/output",
            json!({"Untagged":{"Scalar":"Bool"}}),
        ),
        (
            "on_hash_change",
            "/inputs/0/Untagged/Ref/1",
            json!({"Untagged":{"Scalar":"Bool"}}),
        ),
        (
            "listen",
            "/inputs/3/Untagged/FnPtr/regions/0/late_bound",
            json!(true),
        ),
        (
            "event_function",
            "/inputs/0/Untagged/FnPtr/skip_binder/abi",
            json!("C"),
        ),
    ] {
        let id = named(&source, name);
        let replace = |s: &mut l::Source, value| {
            std::mem::replace(
                declaration(s, id).signature.pointer_mut(path).unwrap(),
                value,
            )
        };
        let old = replace(&mut source, change);
        assert!(
            resolve(&source, &bindings).is_err(),
            "accepted {name} {path}"
        );
        replace(&mut source, old);
    }
    let d = declaration(&mut source, submit);
    d.generics.get_mut("regions").unwrap()[0]["late_bound"] = json!(false);
    assert!(resolve(&source, &bindings).is_err());
    let d = declaration(&mut source, submit);
    d.generics.get_mut("regions").unwrap()[0]["late_bound"] = json!(true);
    d.item_meta
        .name
        .push(serde_json::from_value(json!({"Builtin":["Closure",0]})).unwrap());
    assert!(resolve(&source, &bindings).is_err());
    let d = declaration(&mut source, submit);
    d.item_meta.name.pop();
    d.item_meta.is_local = false;
    assert!(resolve(&source, &bindings).is_err());
    let d = declaration(&mut source, submit);
    d.item_meta.is_local = true;
    let original = std::mem::replace(&mut d.body, json!("Opaque"));
    assert!(resolve(&source, &bindings).is_err());
    declaration(&mut source, submit).body = original;
    let d = declaration(&mut source, submit);
    let bound = d.body["Structured"]["bound_body_regions"].clone();
    let old = std::mem::replace(
        &mut d.body["Structured"]["locals"]["locals"][1]["ty"]["Untagged"]["Ref"][0]["Body"],
        bound,
    );
    assert!(resolve(&source, &bindings).is_err());
    declaration(&mut source, submit).body["Structured"]["locals"]["locals"][1]["ty"]["Untagged"]
        ["Ref"][0]["Body"] = old;
    let mut unauthorized: Value = serde_json::from_slice(&bindings).unwrap();
    unauthorized["callback_state"] = json!("unmount");
    assert!(resolve(&source, &serde_json::to_vec(&unauthorized).unwrap()).is_err());
    assert_eq!(resolve(&source, &bindings).unwrap().state_export, root);
    declaration(&mut source, submit).def_id = root;
    assert_eq!(
        resolve(&source, &bindings).unwrap_err(),
        "duplicate host function identity"
    );
}
