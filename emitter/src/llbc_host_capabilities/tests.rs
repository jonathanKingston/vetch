use super::*;
use serde_json::json;

#[test]
#[ignore = "requires the complete revised TodoMVC Charon extraction and generated Lean host table"]
fn revised_todo_host_result_contracts() {
    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let mut extraction: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut bindings: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let expected = BTreeMap::from([
        ("dom_focus", "result(unit,{name:text})"),
        ("dom_hash", "result(text,{name:text})"),
        ("dom_matches", "result(bool,{name:text})"),
        ("dom_query", "result(u32,{name:text})"),
        ("dom_rect_x", "f64"),
        ("dom_scroll_top", "i32"),
        ("dom_set_scroll_top", "unit"),
        ("dom_storage_get_item", "result(?text,{name:text})"),
    ]);
    // Exercise real declarations and authorize only the selected Result hosts.
    // Other revised hosts include callbacks with a different admission path.
    let functions = extraction["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap();
    for function in functions {
        if let Some(symbol) = function["Ok"]["body"]["Extern"]["symbol"].as_str()
            && !expected.contains_key(symbol)
        {
            *function =
                json!({"Err":{"name":function["Ok"]["item_meta"]["name"],"reason":"Removed"}});
        }
    }
    for field in ["imports", "host_signatures"] {
        bindings[field]
            .as_object_mut()
            .unwrap()
            .retain(|symbol, _| expected.contains_key(symbol.as_str()));
    }
    let run = |extraction: &Value, bindings: &Value| {
        let source = serde_json::from_value(extraction.clone()).unwrap();
        resolve(&source, &serde_json::to_vec(bindings).unwrap())
    };
    let accepted = run(&extraction, &bindings).unwrap();
    assert_eq!(accepted.len(), expected.len());
    for host in &accepted {
        assert_eq!(host.result.contract, expected[host.symbol.as_str()]);
        assert!(!host.result.borrowed);
    }
    let query = accepted
        .iter()
        .find(|host| host.symbol == "dom_query")
        .unwrap();
    assert_eq!(query.parameters.len(), 2);
    assert_eq!(query.parameters[0].contract, "u32");
    assert_eq!(query.parameters[1].contract, "text");
    assert!(query.parameters[1].borrowed);
    let output =
        &extraction["translated"]["fun_decls"][query.declaration]["Ok"]["signature"]["output"];
    let result_id = output["Untagged"]["Adt"]["id"].as_u64().unwrap() as usize;
    let types = &extraction["translated"]["type_decls"];
    assert!(query.result.nominal_types.contains(&result_id));
    assert_eq!(query.result.nominal_types.len(), 3); // Result, DomError, String

    let mut rejected = extraction.clone();
    rejected["translated"]["type_decls"][result_id]["Ok"]["kind"]["Enum"][1]["fields"][0]["ty"] =
        json!({"Untagged":{"TypeVar":{"Free":0}}});
    assert_eq!(
        run(&rejected, &bindings).unwrap_err(),
        "invalid standard Result declaration"
    );

    let mut rejected = extraction.clone();
    let mut duplicate = types[result_id].clone();
    let declarations = rejected["translated"]["type_decls"].as_array_mut().unwrap();
    duplicate["Ok"]["def_id"] = json!(declarations.len());
    declarations.push(duplicate);
    assert_eq!(
        run(&rejected, &bindings).unwrap_err(),
        "duplicate standard Result declaration"
    );

    let mut rejected = extraction.clone();
    rejected["translated"]["fun_decls"][query.declaration]["Ok"]["signature"]["output"]["Untagged"]
        ["Adt"]["generics"]["types"][0] = output.clone();
    assert_eq!(
        run(&rejected, &bindings).unwrap_err(),
        "host result of dom_query: host payload requires a closed local record"
    );

    let mut swapped = bindings.clone();
    swapped["host_signatures"]["dom_query"][1] = json!("result({name:text},u32)");
    assert_eq!(
        run(&extraction, &swapped).unwrap_err(),
        "host schema disagrees with authorized capability: dom_query"
    );
}

#[test]
#[ignore = "requires the complete revised TodoMVC Charon extraction and generated Lean host table"]
fn revised_todo_host_callback_contracts() {
    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let extraction: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let run = |document: &Value, bindings: &Value| {
        let source = serde_json::from_value(document.clone()).unwrap();
        resolve(&source, &serde_json::to_vec(bindings).unwrap())
    };
    let accepted = run(&extraction, &bindings).unwrap();
    let lookup = |symbol| accepted.iter().find(|host| host.symbol == symbol).unwrap();
    let event = lookup("dom_event_function");
    let timer = lookup("dom_timer_function");
    assert_eq!(event.parameters[0].contract, "fn(&mut state,{raw:u32})");
    assert_eq!(timer.parameters[0].contract, "fn(&mut state)");
    assert_eq!(event.result.contract, "{raw:u32}");
    assert_eq!(timer.result, event.result);
    assert_ne!(
        timer.parameters[0].nominal_types,
        event.parameters[0].nominal_types
    );

    let pointer = format!(
        "/translated/fun_decls/{}/Ok/signature/inputs/0/Untagged/FnPtr",
        event.declaration
    );
    let mut wrong_region = extraction.clone();
    wrong_region.pointer_mut(&pointer).unwrap()["skip_binder"]["inputs"][0]["Untagged"]["Ref"][0] =
        json!({"Var":{"Bound":[0,1]}});
    assert_eq!(
        run(&wrong_region, &bindings).unwrap_err(),
        "host parameter of dom_event_function: host callback receiver differs from its bound state record"
    );
    let mut wrong_type = extraction.clone();
    let args = &mut wrong_type.pointer_mut(&pointer).unwrap()["skip_binder"]["inputs"];
    args[1] = json!({"Untagged":{"Scalar":"Bool"}});
    assert_eq!(
        run(&wrong_type, &bindings).unwrap_err(),
        "host schema disagrees with authorized capability: dom_event_function"
    );
    let mut wrong_state = bindings.clone();
    wrong_state["callback_state"] = json!("unmount");
    assert_eq!(
        run(&extraction, &wrong_state).unwrap_err(),
        "host parameter of dom_event_function: host callback state export must have a safe closed Rust signature"
    );
    let mut wrong_output = extraction.clone();
    let declarations = wrong_output["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap();
    let mount = declarations
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            decl["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|path| path["Ident"][0] == "mount")
        })
        .unwrap();
    mount["signature"]["output"] =
        extraction.pointer(&pointer).unwrap()["skip_binder"]["output"].clone();
    assert_eq!(
        run(&wrong_output, &bindings).unwrap_err(),
        "host parameter of dom_event_function: host callback state export must return a closed local record"
    );
}
