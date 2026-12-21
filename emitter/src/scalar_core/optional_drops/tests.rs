use super::*;
use crate::scalar_core::owned_text;

fn witness_source(document: &Value, root: &[&str]) -> Result<(usize, usize)> {
    let source: l::Source = serde_json::from_value(document.clone()).unwrap();
    let declaration = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| {
            decl.item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .eq(root.iter().copied().map(Some))
        })
        .unwrap();
    let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone()).unwrap()
    else {
        panic!("expected unchanged TodoMVC body");
    };
    let option = l::option_schema::identify(&source)?;
    let result_declaration = l::result_schema::identify(&source)?;
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|ty| Some(ty.def_id) == option),
        result_declaration,
        result_drop_source: Some(&source),
        option_drops: Intrinsics::identify(&source, option)?,
        owned_text: owned_text::Intrinsics::identify(&source)?,
        ..RecordContext::default()
    };
    let plan = Plan::build(&body, &declaration.body, &records, None)?;
    Ok((plan.drops.len(), plan.calls.len()))
}

#[test]
#[ignore = "requires a fresh Charon extraction of the revised TodoMVC workspace"]
fn revised_todo_result_cleanup() {
    let source: Value = serde_json::from_slice(
        &std::fs::read(std::env::var_os("LLBC_REVISED_TODO").unwrap()).unwrap(),
    )
    .unwrap();
    assert_eq!(witness_source(&source, &["todomvc", "storage"]), Ok((1, 0)));
    assert_eq!(
        witness_source(&source, &["js_dom", "local_storage"]),
        Ok((3, 1))
    );
    assert_eq!(
        witness_source(&source, &["todomvc", "view", "required"]),
        Ok((0, 1))
    );

    let mut altered = source.clone();
    let functions = altered["translated"]["fun_decls"].as_array_mut().unwrap();
    let storage = functions
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|fun| {
            crate::llbc::wire::path(fun["item_meta"]["name"].clone()).unwrap()
                == json!([{"Ident":["todomvc",0]},{"Ident":["storage",0]}])
        })
        .unwrap();
    let drop = storage["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find_map(|stmt| stmt["kind"].get_mut("Drop"))
        .unwrap();
    drop["fn_ptr"]["generics"]["types"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert_eq!(
        witness_source(&altered, &["todomvc", "storage"]).unwrap_err(),
        "wire release requires exact generated drop instantiation"
    );

    let mut altered = source.clone();
    let functions = altered["translated"]["fun_decls"].as_array_mut().unwrap();
    let standard_result_drop = functions
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|fun| {
            crate::llbc::wire::path(fun["item_meta"]["name"].clone())
                .unwrap()
                .as_array()
                .is_some_and(|path| {
                    matches!(path.as_slice(), [core, result, ty, _, drop]
                if core == &json!({"Ident":["core",0]})
                    && result == &json!({"Ident":["result",0]})
                    && ty == &json!({"Ident":["Result",0]})
                    && drop == &json!({"Builtin":["DropGlue",0]}))
                })
        })
        .unwrap();
    standard_result_drop["body"] = json!({"Structured":null});
    assert_eq!(
        witness_source(&altered, &["todomvc", "storage"]).unwrap_err(),
        "invalid generated Destruct metadata join"
    );
}
