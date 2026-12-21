use super::*;

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn suffix_refuses_changed_source() {
    let mut original: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let path = &["todomvc", "json", "escapes_next"];
    let mut check = |edit: fn(&mut Value)| {
        let body = function_body(&mut original, path);
        let backup = body.clone();
        edit(&mut body[7]["kind"]["Loop"]["statements"]);
        let source: l::Source = serde_json::from_value(original.clone()).unwrap();
        assert!(lower(&source, "escapes_next").is_err());
        *function_body(&mut original, path) = backup;
    };
    check(|b| b[5]["kind"]["Call"]["call"]["safety"] = json!("Unsafe"));
    check(|b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"][0]["skip_binder"]
            ["Untagged"]["kind"]["TraitImpl"]["id"] = json!(0)
    });
    check(|b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"][1]["skip_binder"]
            ["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0]["Body"] = json!(99999)
    });
    check(|b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] =
            json!(0)
    });
    check(|b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][0] =
            json!(0)
    });
    check(|b| {
        b[7]["kind"]["Switch"]["branches"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1)
    });
    check(|b| b[5]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] = json!("Return"));
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn replacement_and_split_refuse_mutations() {
    let mut original: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut check = |name: &str, edit: fn(&mut Value)| {
        let path = &["todomvc", "json", name];
        let body = function_body(&mut original, path);
        let backup = body.clone();
        if name == "encode_text" {
            edit(
                &mut body[11]["kind"]["Loop"]["statements"][4]["kind"]["Switch"]["branches"][0]["statements"],
            );
        } else {
            edit(&mut body[8]["kind"]["Loop"]["statements"]);
        }
        let source: l::Source = serde_json::from_value(original.clone()).unwrap();
        assert!(lower(&source, name).is_err());
        *function_body(&mut original, path) = backup;
    };
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][1] =
            json!({"Body":99999})
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"][0]["Untagged"]["Ref"]
            [2] = json!("Mut")
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["args"][0]["Move"]["kind"]["Local"] = json!(17)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"] =
            json!(0)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]["statements"]
            [0]["kind"] = json!("Return")
    });
    check("encode_text", |b| {
        b[44]["kind"]["Drop"]["on_unwind"]["statements"][0]["kind"] = json!("Return")
    });
    check("encode_text", |b| {
        b[45]["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] = json!(9)
    });
    check("encode_text", |b| {
        b[26]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]["kind"]
            ["Local"] = json!(20)
    });
    check("decode_escapes", |b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1] =
            json!(2)
    });
    check("decode_escapes", |b| {
        b[11]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][0]["kind"]["Projection"]
            [1]["Field"][0] = json!(0)
    });
    check("decode_escapes", |b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"] = json!([])
    });
}

// Source-site coverage includes callers awaiting separate record/vector
// ownership contracts. This check is deliberately earlier than admission.
#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn unchanged_source_inventory() {
    use owned_text::prefix::{Method::*, Plan};
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let option = l::option_schema::identify(&source).unwrap().unwrap();
    let records = RecordContext {
        owned_text: owned_text::Intrinsics::identify(&source).unwrap(),
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == option),
        pattern_source: Some(&source),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|g| (g.def_id, g))
            .collect(),
        text_callees: crate::scalar_core::text_calls::identify(&source),
        ..Default::default()
    };
    for (name, counts) in [
        ("encode_number", [0, 0, 0, 0, 3, 1]),
        ("leading_digit", [1, 0, 0, 0, 0, 0]),
        ("decode_number", [1, 0, 0, 0, 0, 0]),
        ("encode_text", [0, 0, 0, 1, 3, 0]),
        ("escapes_next", [0, 1, 0, 0, 0, 0]),
        ("decode_escapes", [1, 0, 1, 0, 3, 1]),
        ("decode_text", [1, 0, 1, 0, 2, 1]),
        ("decode_bool", [2, 0, 0, 0, 0, 0]),
        ("decode_task", [4, 0, 0, 0, 0, 0]),
        ("encode", [0, 0, 0, 0, 13, 0]),
        ("decode", [7, 0, 0, 0, 0, 0]),
    ] {
        let decl = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|d| {
                d.item_meta
                    .name
                    .iter()
                    .map(l::PathPart::ident)
                    .eq(["todomvc", "json", name].map(Some))
            })
            .unwrap();
        let l::Body::Structured(body) = serde_json::from_value(decl.body.clone()).unwrap() else {
            panic!("expected the original body")
        };
        let plan =
            Plan::build(&body, &decl.body, &records).unwrap_or_else(|e| panic!("{name} {e}"));
        if name == "decode_task" {
            let mut changed = decl.body.clone();
            let branch = &mut changed["Structured"]["body"]["statements"][9]["kind"]["Switch"]["branches"]
                [1]["statements"][12]["kind"]["Switch"]["branches"][1]["statements"];
            branch[13]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1] =
                json!(0);
            let l::Body::Structured(changed_body) =
                serde_json::from_value(changed.clone()).unwrap()
            else {
                panic!("expected original body")
            };
            assert!(Plan::build(&changed_body, &changed, &records).is_err());
        }
        let mut calls = vec![];
        call_sites(&body.body, &mut calls);
        let origins = calls
            .iter()
            .filter_map(|call| plan.origin(call))
            .map(|o| (o.owner, o.field, o.subject))
            .collect::<Vec<_>>();
        let expected = match name {
            "decode_task" => vec![(6, Some(1), 11), (16, Some(1), 21), (26, Some(1), 30)],
            "decode" => vec![
                (6, Some(1), 11),
                (16, Some(1), 21),
                (20, None, 29),
                (37, Some(1), 47),
                (37, Some(1), 53),
                (20, None, 60),
            ],
            _ => vec![],
        };
        assert_eq!(origins, expected, "{name}");
        assert_eq!(
            [Prefix, Suffix, Split, Replace, Add, New].map(|m| calls
                .iter()
                .filter(|call| plan.method(call) == Some(m))
                .count()),
            counts,
            "{name}"
        );
    }
}

// A checked scalar export exercises the real manifest path. Text-input
// helpers remain private. The direct Core tests above deliberately supply
// test-only adapters for those inputs without changing the LLBC ABI.
#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn scalar_manifest_and_original_bytes() {
    let input = read("LLBC_REVISED_TODO");
    let auth = read("LLBC_REVISED_TODO_HOSTS");
    let mut manifest = json!({"roots":["encode_number","encode_text","decode_text","decode_bool","decode_number"],"exports":[{"name":"formatNumber","function":0}],"boundary":"checked_rust_scalars"});
    let compile = |source: &[u8], manifest: &Value| {
        let (unit, _) = crate::compilation::compile_hosted_llbc_wire(
            source,
            manifest.to_string().as_bytes(),
            &auth,
        )?;
        backend_js::lower_unit(&unit)
            .map(|m| m.source().to_owned())
            .map_err(|e| format!("{e:?}"))
    };
    let original = compile(&input, &manifest).unwrap();
    assert_eq!(
        original.as_bytes(),
        compile(&input, &manifest).unwrap().as_bytes()
    );
    let mut document: Value = serde_json::from_slice(&input).unwrap();
    // Change a well-typed operand order. The bytes must track the source.
    let steps = function_body(&mut document, &["todomvc", "json", "encode_text"]);
    steps[11]["kind"]["Loop"]["statements"][4]["kind"]["Switch"]["branches"][0]["statements"][40]["kind"]["Call"]["call"]["args"].as_array_mut().unwrap().swap(1,2);
    assert_ne!(
        original,
        compile(&serde_json::to_vec(&document).unwrap(), &manifest).unwrap()
    );
    // A selected foreign declaration can never be admitted by spelling.
    for method in [
        "replace",
        "strip_prefix",
        "strip_suffix",
        "split_once",
        "add",
        "new",
    ] {
        let slot = document["translated"]["fun_decls"]
            .as_array()
            .unwrap()
            .iter()
            .position(|d| {
                let Ok(serde_json::Value::Array(path)) =
                    crate::llbc::wire::path(d["Ok"]["item_meta"]["name"].clone())
                else {
                    return false;
                };
                path.len() == 4
                    && matches!(path[0]["Ident"][0].as_str(), Some("alloc" | "core"))
                    && matches!(path[1]["Ident"][0].as_str(), Some("string" | "str"))
                    && path[3]["Ident"][0] == method
            })
            .unwrap();
        document["translated"]["fun_decls"][slot]["Ok"]["signature"]["is_unsafe"] = json!(true);
        assert!(
            compile(&serde_json::to_vec(&document).unwrap(), &manifest).is_err(),
            "{method}"
        );
        document["translated"]["fun_decls"][slot]["Ok"]["signature"]["is_unsafe"] = json!(false);
    }
    manifest["boundary"] = json!("checked_rust_text");
    assert_eq!(
        compile(&input, &manifest).unwrap_err(),
        "borrowed text boundary requires Aeneas"
    );
}
