use super::*;
use llbc_emit_js::llbc_host_capabilities;
use std::{fs, path::Path};

mod direct_results;
mod handles;
mod optional;
mod text_bool;

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

const TEST_BINDINGS: &[u8] = br#"{
    "imports": {
        "emit_notice": ["./fixture-host.mjs", "emit_notice"],
        "find_topic": ["./fixture-host.mjs", "find_topic"],
        "next_topic": ["./fixture-host.mjs", "next_topic"],
        "emit_text": ["./fixture-host.mjs", "emit_text"],
        "attach_topic": ["./fixture-host.mjs", "attach_topic"],
        "read_key": ["./fixture-host.mjs", "read_key"],
        "host_pair": ["./fixture-host.mjs", "host_pair"],
        "host_insert": ["./fixture-host.mjs", "host_insert"],
        "set_pair": ["./fixture-host.mjs", "set_pair"],
        "set_flag": ["./fixture-host.mjs", "set_flag"]
    },
    "host_signatures": {
        "emit_notice": [["u32"], "unit"],
        "find_topic": [["u32"], "u32"],
        "next_topic": [["u32"], "u32"],
        "emit_text": [["u32", "text"], "unit"],
        "attach_topic": [["u32", "text", "u32"], "u32"],
        "read_key": [["u32"], "u32"],
        "host_pair": [["u32", "u32"], "unit"],
        "host_insert": [["u32", "u32", "u32"], "unit"],
        "set_pair": [["u32", "text", "text"], "unit"],
        "set_flag": [["u32", "bool"], "unit"]
    }
}"#;

fn named<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn witness(input: &Value, bindings: &[u8], name: &str) -> Result<Leaf> {
    let source: l::Source =
        serde_json::from_value(input.clone()).map_err(|error| error.to_string())?;
    // The legacy binary compiles its own decoder. Resolve the very same
    // input through the library's authorized-capability resolver in both.
    let host_source = serde_json::from_value(input.clone()).map_err(|error| error.to_string())?;
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|declaration| Some(declaration.def_id) == option),
        host_regions: llbc_host_capabilities::resolve(&host_source, bindings)?
            .iter()
            .map(|capability| (capability.declaration, capability.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    check(&source, named(&source, name), &records)
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC and approved host table"]
fn actual_readonly_element_receiver_leaves() {
    let input = read(std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    assert_eq!(
        witness(&input, &bindings, "focus").unwrap(),
        Leaf {
            receiver: 6,
            host: 46,
            arguments: vec![Input::ReceiverField(0)],
            static_text_argument: None,
            result: Output::Unit,
        }
    );
    assert_eq!(
        witness(&input, &bindings, "listen").unwrap(),
        Leaf {
            receiver: 6,
            host: 51,
            arguments: vec![
                Input::ReceiverField(0),
                Input::Argument(1),
                Input::Argument(2)
            ],
            static_text_argument: None,
            result: Output::Record(8),
        }
    );
    assert_eq!(
        witness(&input, &bindings, "set_markup").unwrap(),
        Leaf {
            receiver: 6,
            host: 30,
            arguments: vec![Input::ReceiverField(0), Input::Argument(1)],
            static_text_argument: Some(1),
            result: Output::Unit,
        }
    );
    let source: l::Source = serde_json::from_value(input).unwrap();
    let records = RecordContext {
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        ..RecordContext::default()
    };
    for (caller, utf8_bytes) in [("install", 887), ("new_row", 224)] {
        let declaration = named(&source, caller);
        let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone()).unwrap()
        else {
            panic!("expected original structured caller");
        };
        let statements = &body.body.statements;
        let (position, call) = statements
            .iter()
            .enumerate()
            .find_map(|(position, statement)| {
                let l::StatementKind::Call(call) = &statement.kind else {
                    return None;
                };
                let l::Function::Regular(target) = &call.call.func;
                matches!(target.kind, l::FunctionKind::Fun(54)).then_some((position, call))
            })
            .unwrap();
        let l::Function::Regular(target) = &call.call.func;
        assert_eq!(target.generics["regions"].len(), 1);
        let [_, l::Operand::Move(text)] = call.call.args.as_slice() else {
            panic!("expected exact retained static text argument");
        };
        let l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) = &statements[position - 1].kind
        else {
            panic!("expected directly prepared promoted string");
        };
        assert!(local(text).is_some());
        assert_eq!(local(text), local(dest));
        assert_eq!(shape(text.ty.get()).unwrap(), shape(dest.ty.get()).unwrap());
        assert_eq!(
            promoted_str::literal(borrow, &records).unwrap().len(),
            utf8_bytes
        );
    }
}

fn method<'a>(input: &'a mut Value, name: &str) -> &'a mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            decl["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()
}

fn refuses(base: &Value, name: &str, reason: &str, edit: impl FnOnce(&mut Value)) {
    let mut changed = base.clone();
    edit(method(&mut changed, name));
    assert_eq!(witness(&changed, TEST_BINDINGS, name).unwrap_err(), reason);
}

#[test]
#[ignore = "requires freshly pinned Charon source for the Rust fixture"]
fn fresh_readonly_leaf_identity_and_nonescape() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_READONLY_LEAF_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        handles::verify_fixture(&input, target);
        optional::verify_fixture(&input, target);
        text_bool::verify_fixture(&input, target);
        let source: l::Source = serde_json::from_value(input.clone()).unwrap();
        let notified = witness(&input, TEST_BINDINGS, "notify").unwrap();
        let subscribed = witness(&input, TEST_BINDINGS, "subscribe").unwrap();
        assert_eq!(notified.host, named(&source, "emit_notice").def_id);
        assert_eq!(notified.arguments, [Input::ReceiverField(1)]);
        assert_eq!(notified.result, Output::Unit);
        assert_eq!(subscribed.receiver, notified.receiver);
        assert_eq!(subscribed.host, named(&source, "attach_topic").def_id);
        assert_eq!(
            subscribed.arguments,
            [
                Input::ReceiverField(1),
                Input::Argument(1),
                Input::Argument(2)
            ]
        );
        assert!(matches!(subscribed.result, Output::Record(_)));
        assert_eq!(notified.static_text_argument, None);
        assert_eq!(subscribed.static_text_argument, None);
        let static_unit = witness(&input, TEST_BINDINGS, "set_static").unwrap();
        assert_eq!(static_unit.host, named(&source, "emit_text").def_id);
        assert_eq!(
            static_unit.arguments,
            [Input::ReceiverField(1), Input::Argument(1)]
        );
        assert_eq!(static_unit.static_text_argument, Some(1));
        assert_eq!(static_unit.result, Output::Unit);
        let positional = witness(&input, TEST_BINDINGS, "set_static_with_code").unwrap();
        assert_eq!(positional.host, subscribed.host);
        assert_eq!(
            positional.arguments,
            [
                Input::ReceiverField(1),
                Input::Argument(2),
                Input::Argument(1)
            ]
        );
        assert_eq!(positional.static_text_argument, Some(2));
        assert_eq!(positional.result, subscribed.result);
        assert_eq!(
            witness(&input, TEST_BINDINGS, "two_text_sources").unwrap_err(),
            "readonly leaf allows at most one shared string argument"
        );

        let static_signature = "/signature/inputs/1/Untagged/Ref/0";
        for (name, region, expected) in [
            (
                "set_static",
                json!({"Var":{"Free":1}}),
                "readonly leaf requires exact late-bound shared regions",
            ),
            (
                "set_static",
                json!({"Var":{"Free":0}}),
                "readonly leaf source argument or region mismatch",
            ),
            (
                "set_static",
                json!({"Body":3}),
                "readonly leaf source argument or region mismatch",
            ),
            (
                "set_static",
                json!("Erased"),
                "readonly leaf requires exact region identity",
            ),
            (
                "subscribe",
                json!("Static"),
                "readonly leaf requires exact late-bound shared regions",
            ),
        ] {
            refuses(&input, name, expected, |d| {
                *d.pointer_mut(static_signature).unwrap() = region;
            });
        }
        refuses(
            &input,
            "set_static",
            "readonly leaf requires exact late-bound shared regions",
            |d| {
                let binders = d["generics"]["regions"].as_array_mut().unwrap();
                let mut extra = binders[0].clone();
                extra["index"] = json!(1);
                binders.push(extra);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf requires exact late-bound shared regions",
            |d| {
                d["generics"]["regions"].as_array_mut().unwrap().swap(0, 1);
            },
        );
        refuses(
            &input,
            "set_static",
            "readonly leaf body local or region mismatch",
            |d| {
                d["body"]["Structured"]["locals"]["locals"][2]["ty"]["Untagged"]["Ref"][0] =
                    json!("Static");
            },
        );
        refuses(
            &input,
            "set_static",
            "readonly leaf requires exact region identity",
            |d| {
                d["signature"]["inputs"][0]["Untagged"]["Ref"][0] = json!("Static");
            },
        );
        for name in ["escape", "duplicate", "writable"] {
            assert!(witness(&input, TEST_BINDINGS, name).is_err(), "{name}");
        }
        let mut wrong_nominal = input.clone();
        let receiver = wrong_nominal["translated"]["type_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|decl| decl["def_id"] == notified.receiver)
            .unwrap();
        receiver["kind"]["Struct"][1]["ty"] = json!({"Untagged":{"Scalar":"Bool"}});
        assert_eq!(
            witness(&wrong_nominal, TEST_BINDINGS, "notify").unwrap_err(),
            "readonly leaf requires a closed u32-field product"
        );

        let field =
            "/body/Structured/body/statements/3/kind/Assign/1/Use/0/Copy/0/kind/Projection/1/Field";
        let raw_copy = "/body/Structured/body/statements/3/kind/Assign/1/Use/0/Copy/1";
        let host = "/body/Structured/body/statements/8/kind/Call";
        let reborrow = "/body/Structured/body/statements/5/kind/Assign/1/Ref";
        let mut wrong_impl = input.clone();
        let implementation_id = method(&mut wrong_impl, "notify").pointer(raw_copy).unwrap()
            ["Untagged"]["kind"]["TraitImpl"]["id"].as_u64().unwrap();
        let implementation = wrong_impl["translated"]["trait_impls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|slot| slot.get_mut("Ok"))
            .find(|entry| entry["def_id"] == implementation_id)
            .unwrap();
        implementation["is_unsafe"] = json!(true);
        assert_eq!(
            witness(&wrong_impl, TEST_BINDINGS, "notify").unwrap_err(),
            "readonly leaf requires exact primitive u32 Copy provenance"
        );

        let host_call = |d: &mut Value, tail: &str, replacement: Value| {
            *d.pointer_mut(&format!("{host}{tail}")).unwrap() = replacement;
        };
        refuses(
            &input,
            "notify",
            "readonly leaf receiver field identity/type mismatch",
            |d| {
                d.pointer_mut(field).unwrap()[1] = json!(99);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires a field, value argument, or exact string reborrow",
            |d| {
                d.pointer_mut(field).unwrap()[0] = json!(0);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires exact primitive u32 Copy operand",
            |d| {
                d.pointer_mut(raw_copy).unwrap()["Untagged"]["kind"]["TraitImpl"]["id"] =
                    json!(999);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires exact late-bound shared regions",
            |d| {
                d["generics"]["regions"][0]["late_bound"] = json!(false);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires the original inherent receiver declaration",
            |d| {
                d["src"] = json!("Normal");
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf source argument or region mismatch",
            |d| {
                let locals = d["body"]["Structured"]["locals"]["locals"]
                    .as_array_mut()
                    .unwrap();
                assert_eq!(locals[2]["index"], 2);
                locals.remove(2);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf body local or region mismatch",
            |d| {
                d["body"]["Structured"]["locals"]["locals"][2]["ty"]["Untagged"]["Ref"][0] =
                    json!({"Body":7000});
            },
        );
        refuses(
            &input,
            "subscribe",
            "string reborrow pointer metadata base/type mismatch",
            |d| {
                d.pointer_mut(reborrow).unwrap()["ptr_metadata"]["Read"]["kind"]["Projection"][0]
                    ["kind"]["Local"] = json!(1);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf string reborrow changes argument identity or region",
            |d| {
                d.pointer_mut(reborrow).unwrap()["ptr_metadata"]["Read"]["kind"]["Projection"][0]
                    ["ty"]["Untagged"]["Ref"][0] = json!({"Body":0});
            },
        );
        refuses(&input, "subscribe", "host call region out of scope", |d| {
            host_call(
                d,
                "/call/func/Regular/generics/regions/0",
                json!({"Body":7000}),
            );
        });
        refuses(
            &input,
            "subscribe",
            "readonly leaf requires an approved host declaration",
            |d| {
                host_call(d, "/call/func/Regular/kind/Fun", json!(7000));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf host unwind must retire only the original arguments in order",
            |d| {
                host_call(d, "/on_unwind/statements/0/kind/StorageDead", json!(1));
            },
        );
        refuses(
            &input,
            "subscribe",
            "scalar Core refuses call unwind effects",
            |d| {
                host_call(d, "/on_unwind/statements/0/kind", json!("Return"));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf place identity/type mismatch",
            |d| {
                host_call(d, "/call/args/2/Move/kind/Local", json!(3));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf result must construct the declared owned host result",
            |d| {
                d["body"]["Structured"]["body"]["statements"][12]["kind"]["Assign"][1]["Aggregate"]
                    [1] = json!([]);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf result or argument scope escapes",
            |d| {
                let statements = d["body"]["Structured"]["body"]["statements"]
                    .as_array_mut()
                    .unwrap();
                let mut extra = statements[15].clone();
                extra["id"] = json!(7000);
                statements.insert(15, extra);
            },
        );
    }
}
