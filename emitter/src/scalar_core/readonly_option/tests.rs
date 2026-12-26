use super::*;
use std::{fs, path::Path};

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn find_decl<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn raw_decl<'a>(input: &'a mut Value, name: &str) -> &'a mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|entry| {
            entry["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()
}

fn selected_call(declaration: &l::Declaration) -> usize {
    declaration.body["Structured"]["body"]["statements"]
        .as_array()
        .unwrap()
        .iter()
        .position(|statement| statement["kind"].get("Call").is_some())
        .unwrap()
}

fn witness(input: &Value, caller: &str, position: Option<usize>) -> Result<Witness> {
    let source: l::Source =
        serde_json::from_value(input.clone()).map_err(|error| error.to_string())?;
    assert_eq!(source.charon_version, "0.1.343");
    assert_eq!(source.translated.preset, "Aeneas");
    assert!(!source.has_errors);
    let caller = find_decl(&source, caller);
    check(
        &source,
        caller,
        position.unwrap_or_else(|| selected_call(caller)),
        1,
    )
}

fn refuses(base: &Value, reason: &str, edit: impl FnOnce(&mut Value)) {
    let mut mutation = base.clone();
    edit(&mut mutation);
    assert_eq!(
        witness(&mutation, "when_readonly", None).unwrap_err(),
        reason
    );
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn actual_apply_forwards_editing_to_render() {
    let mut input = read(std::env::var_os("LLBC_READONLY_OPTION_ACTUAL").unwrap());
    let proof = witness(&input, "apply", Some(14)).unwrap();
    assert_eq!(
        proof,
        Witness {
            callee: 137,
            argument: 1,
            owner: 1,
            owner_type: 17,
            field: 1,
            reserved: 16,
            forwarded: 15,
            reservation_id: 149,
            reborrow_id: 150,
            call_id: 154,
            option_matches: vec![4833],
            payload_reads: vec![4823],
            place_mentions: vec![4818],
        }
    );
    // A loan passed down an exceptional effect edge also escapes, even
    // though neither ordinary render usage nor its selected match changed.
    let render = raw_decl(&mut input, "render");
    let body = &mut render["body"]["Structured"]["body"];
    let formal = body["statements"][163]["kind"]["Loop"]["statements"][31]["kind"]
        ["Switch"]["data"]["scrutinee"]["Discriminant"]["kind"]["Projection"][0].clone();
    let unwind = body["statements"][5]["kind"]["Call"]["on_unwind"]["statements"]
        .as_array_mut()
        .unwrap();
    let mut extra = unwind[0].clone();
    extra["id"] = json!(60_000);
    extra["kind"] = json!({"Borrowck":{"FakeRead":formal}});
    unwind.insert(0, extra);
    assert_eq!(
        witness(&input, "apply", Some(14)).unwrap_err(),
        "readonly option callee loan has an unsupported or escaping use"
    );
}

#[test]
#[ignore = "requires fresh pinned Charon extraction for both pointer profiles"]
fn scoped_readonly_option_identity_and_refusal() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_READONLY_OPTION_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        let source: l::Source = serde_json::from_value(input.clone()).unwrap();
        let found = witness(&input, "when_readonly", None).unwrap();
        assert_eq!(found.callee, find_decl(&source, "render").def_id);
        assert_eq!((found.owner, found.field), (1, 1));
        assert_eq!(found.option_matches.len(), 1);
        assert_eq!(found.payload_reads.len(), 1);
        assert_eq!(
            witness(&input, "call_with_alias", None).unwrap_err(),
            "readonly option callee loan has an unsupported or escaping use"
        );
        for name in ["call_writable", "call_escape"] {
            assert!(witness(&input, name, None).is_err(), "{name}");
        }
        let call = selected_call(find_decl(&source, "when_readonly"));
        let stmt = |i| format!("/body/Structured/body/statements/{i}/kind");
        let bad_loan = "readonly option requires an immediate shared field loan and reborrow";
        let loan_escape = "readonly option caller loan or reborrow escapes";
        let callee_escape = "readonly option callee loan has an unsupported or escaping use";
        refuses(&input, bad_loan, |change| {
            raw_decl(change, "when_readonly")
                .pointer_mut(&stmt(call - 2))
                .unwrap()["Assign"][1]["Ref"]["kind"] = json!("Mut");
        });
        refuses(&input, bad_loan, |change| {
            raw_decl(change, "when_readonly")
                .pointer_mut(&stmt(call - 1))
                .unwrap()["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]["kind"]["Local"] =
                json!(1);
        });
        refuses(
            &input,
            "readonly option projected field disagrees with the original declaration",
            |change| {
                raw_decl(change, "when_readonly")
                    .pointer_mut(&stmt(call - 2))
                    .unwrap()["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1] =
                    json!(0);
            },
        );
        refuses(&input, bad_loan, |change| {
            raw_decl(change, "when_readonly")
                .pointer_mut(&stmt(call - 1))
                .unwrap()["Assign"][0]["ty"]["Untagged"]["Ref"][0]["Body"] = json!(6000);
        });
        refuses(
            &input,
            "borrow metadata must be the exact unit constant",
            |change| {
                raw_decl(change, "when_readonly")
                    .pointer_mut(&stmt(call - 2))
                    .unwrap()["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["kind"]["Adt"]
                    [0] = json!(0);
            },
        );
        refuses(&input, loan_escape, |change| {
            let statements =
                raw_decl(change, "when_readonly")["body"]["Structured"]["body"]["statements"]
                    .as_array_mut()
                    .unwrap();
            let loan = statements[call]["kind"]["Call"]["call"]["args"][1]["Move"].clone();
            let mut extra = statements[call + 1].clone();
            extra["id"] = json!(6000);
            extra["kind"] = json!({"Borrowck":{"FakeRead":loan}});
            statements.insert(call + 1, extra);
        });
        refuses(
            &input,
            "readonly option caller loan lifetime extends beyond the call",
            |change| {
                let statements =
                    raw_decl(change, "when_readonly")["body"]["Structured"]["body"]["statements"]
                        .as_array_mut()
                        .unwrap();
                let mut extra = statements[call + 1].clone();
                extra["id"] = json!(6000);
                let owner =
                    statements[call - 2]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"]
                        [0]["kind"]["Projection"][0]
                        .clone();
                extra["kind"] = json!({"PlaceMention":owner});
                statements.insert(call + 1, extra);
            },
        );
        let render = find_decl(&source, "render");
        let switch_path =
            locate_kind(&render.body["Structured"]["body"], found.option_matches[0]).unwrap();
        let payload_path =
            locate_kind(&render.body["Structured"]["body"], found.payload_reads[0]).unwrap();
        let switch_path = format!("/body/Structured/body{switch_path}");
        let payload_path = format!("/body/Structured/body{payload_path}");
        refuses(
            &input,
            "optional record discriminant identity or arm mismatch",
            |change| {
                raw_decl(change, "render")
                    .pointer_mut(&switch_path)
                    .unwrap()["Switch"]["data"]["branches"][1][0]["Untagged"]["kind"]["Discriminant"]
                    [1] = json!(0);
            },
        );
        refuses(&input, callee_escape, |change| {
            let edit = raw_decl(change, "render")
                .pointer_mut(&payload_path)
                .unwrap();
            let payload = edit["Assign"][1]["Use"][0]["Copy"][0].clone();
            edit["Assign"][1]["Use"][0] = json!({"Move":payload});
        });
        refuses(
            &input,
            "readonly option requires the checked Some u32 payload copy",
            |change| {
                raw_decl(change, "render")
                    .pointer_mut(&payload_path)
                    .unwrap()["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]
                    ["id"] = json!(6000);
            },
        );
        refuses(
            &input,
            "readonly option callee loan body type or region mismatch",
            |change| {
                raw_decl(change, "render")["body"]["Structured"]["locals"]["locals"][2]["ty"]["Untagged"]
                    ["Ref"][2] = json!("Mut");
            },
        );
    }
}

fn locate_kind(block: &Value, id: l::Id) -> Option<String> {
    for (position, statement) in block["statements"].as_array()?.iter().enumerate() {
        let prefix = format!("/statements/{position}/kind");
        if statement["id"] == id {
            return Some(prefix);
        }
        let kind = &statement["kind"];
        if let Some(suffix) = locate_kind(&kind["Loop"], id) {
            return Some(format!("{prefix}/Loop{suffix}"));
        }
        if let Some(branches) = kind["Switch"]["branches"].as_array() {
            for (index, branch) in branches.iter().enumerate() {
                if let Some(suffix) = locate_kind(branch, id) {
                    return Some(format!("{prefix}/Switch/branches/{index}{suffix}"));
                }
            }
        }
    }
    None
}
