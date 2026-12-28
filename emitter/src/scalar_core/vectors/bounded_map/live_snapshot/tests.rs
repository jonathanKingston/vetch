use super::*;
use serde_json::json;
use std::{fs, path::PathBuf};

fn input(path: impl Into<PathBuf>) -> Value {
    serde_json::from_slice(&fs::read(path.into()).unwrap()).unwrap()
}

fn selected(source: &l::Source) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("snapshot"))
        .unwrap()
}

fn witness(data: &Value) -> Result<Witness> {
    let source: l::Source = serde_json::from_value(data.clone()).unwrap();
    let candidate = selected(&source);
    let checked = certify(&source, candidate)?;
    assert!(ptr::eq(checked.declaration(), candidate));
    Ok(checked.roles)
}

fn function(data: &mut Value, id: l::Id) -> &mut Value {
    data["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

fn root(data: &mut Value, function_id: l::Id) -> &mut Vec<Value> {
    function(data, function_id)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn traversal<'a>(data: &'a mut Value, function_id: l::Id, roles: &Witness) -> &'a mut Vec<Value> {
    root(data, function_id)[roles.traversal.position]["kind"]["Loop"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn refusal(name: &str, input: &Value, edit: impl FnOnce(&mut Value), reason: &str) {
    let mut forged = input.clone();
    edit(&mut forged);
    let error = witness(&forged).unwrap_err();
    assert!(error.contains(reason), "{name}: {error}");
}

#[test]
#[ignore = "requires exact retained unchanged TodoMVC LLBC"]
fn unchanged_snapshot_inventory_keeps_separate_live_observations() {
    let source = input(PathBuf::from(
        std::env::var_os("LLBC_LIVE_SNAPSHOT_ACTUAL").unwrap(),
    ));
    let roles = witness(&source).unwrap();
    assert_eq!(roles.input, (1, 0));
    assert_eq!(
        [roles.model, roles.task, roles.saved_task, roles.snapshot],
        [22, 19, 24, 25]
    );
    assert_eq!(
        [
            roles.guard_cast.statement_id,
            roles.length_loan.statement_id,
            roles.length.statement_id,
            roles.comparison.statement_id,
            roles.guard.statement_id,
            roles.index_loan.statement_id,
            roles.index_cast.statement_id,
            roles.index.statement_id,
            roles.element_loan.statement_id
        ],
        [3029, 3033, 3043, 3045, 3048, 3054, 3058, 3069, 3072]
    );
    assert_eq!(
        roles
            .row_fields
            .map(|read| (read.field, read.site.statement_id)),
        [(0, 3079), (1, 3081), (2, 3085)]
    );
    assert_eq!(
        [
            roles.reservation.statement_id,
            roles.title_view.statement_id,
            roles.title_copy.statement_id,
            roles.row.statement_id,
            roles.append.statement_id,
            roles.increment.statement_id,
            roles.advance.statement_id
        ],
        [3076, 3095, 3106, 3108, 3141, 3145, 3147]
    );
    assert_eq!((roles.version_declaration, roles.version_value), (125, 1));
    assert_eq!(
        [
            roles.snapshot_version.statement_id,
            roles.next_id.site.statement_id,
            roles.terminal_move.statement_id,
            roles.result.statement_id,
            roles.drop_moved.statement_id,
            roles.drop_output.statement_id
        ],
        [3171, 3173, 3175, 3176, 3186, 3195]
    );
    assert_eq!(roles.next_id.field, 1);
}

#[test]
#[ignore = "requires fresh pinned host and wasm32 snapshot/retained Drop fixtures"]
fn live_witness_fresh_nominal_authority_and_hostile_controls() {
    let stage = PathBuf::from(std::env::var_os("LLBC_LIVE_SNAPSHOT_FIXTURE").unwrap());
    for (target, pointer) in [
        ("host", core_ir::PointerWidth::Bits64),
        ("wasm32", core_ir::PointerWidth::Bits32),
    ] {
        let data = input(stage.join(format!("{target}.llbc")));
        let source: l::Source = serde_json::from_value(data.clone()).unwrap();
        let duplicate: l::Source = serde_json::from_value(data.clone()).unwrap();
        assert_eq!(
            certify(&source, selected(&duplicate)).err().as_deref(),
            Some("live snapshot requires its original unique LLBC declaration")
        );
        let declaration = selected(&source).def_id;
        let roles = witness(&data).unwrap();
        assert_eq!(roles.pointer_width, pointer);
        assert_eq!(roles.row_fields.map(|read| read.field), [0, 1, 2]);
        assert_eq!(roles.version_value, 1);
        assert!(roles.length_loan.position < roles.index_loan.position);
        assert!(roles.append.position < roles.increment.position);
        assert!(roles.snapshot_version.position < roles.next_id.site.position);
        let custom = input(stage.join(format!("{target}-drop.llbc")));
        assert!(witness(&custom).is_err());

        refusal(
            "duplicate declaration authority",
            &data,
            |p| {
                let duplicate = function(p, declaration).clone();
                p["translated"]["fun_decls"]
                    .as_array_mut()
                    .unwrap()
                    .push(serde_json::json!({"Ok":duplicate}));
            },
            "original unique LLBC declaration",
        );
        refusal(
            "different same-type input fields",
            &data,
            |p| {
                let model = p["translated"]["type_decls"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .filter_map(|slot| slot.get_mut("Ok"))
                    .find(|d| d["def_id"] == roles.model)
                    .unwrap();
                let fields = model["kind"]["Struct"].as_array_mut().unwrap();
                let replacement = fields.len();
                let mut extra = fields[roles.input.1].clone();
                extra["name"] = json!("other");
                fields.push(extra);
                traversal(p, declaration, &roles)[roles.index_loan.position]["kind"]["Assign"][1]
                    ["Ref"]["place"]["kind"]["Projection"][1]["Field"][1] = json!(replacement);
            },
            "data flow mismatch",
        );
        refusal(
            "forged std len declaration",
            &data,
            |p| {
                let target =
                    traversal(p, declaration, &roles)[roles.length.position]["kind"]["Call"]["call"]
                        ["func"]["Regular"]["kind"]["Fun"]
                        .as_u64()
                        .unwrap() as l::Id;
                function(p, target)["signature"]["is_unsafe"] = json!(true);
            },
            "Vec::len declaration identity or signature mismatch",
        );
        refusal(
            "reuse earlier capture for keyed read",
            &data,
            |p| {
                let steps = traversal(p, declaration, &roles);
                let len_ref = steps[roles.length_loan.position]["kind"]["Assign"][0].clone();
                steps[roles.index.position]["kind"]["Call"]["call"]["args"][0] =
                    json!({"Move":len_ref});
            },
            "data flow mismatch",
        );
        refusal(
            "index operand substitutes earlier usize temporary",
            &data,
            |p| {
                let steps = traversal(p, declaration, &roles);
                let old = steps[roles.guard_cast.position]["kind"]["Assign"][0].clone();
                steps[roles.index.position]["kind"]["Call"]["call"]["args"][1] =
                    json!({"Move":old});
            },
            "data flow mismatch",
        );
        refusal(
            "row id and done order",
            &data,
            |p| {
                traversal(p, declaration, &roles).swap(
                    roles.row_fields[0].site.position,
                    roles.row_fields[1].site.position,
                );
            },
            "data flow mismatch",
        );
        refusal(
            "forged row Copy proof",
            &data,
            |p| {
                traversal(p, declaration, &roles)[roles.row_fields[1].site.position]["kind"]["Assign"]
                    [1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] = json!(9_000);
            },
            "exact primitive Copy provenance",
        );
        refusal(
            "forged cursor increment Copy proof",
            &data,
            |p| {
                traversal(p, declaration, &roles)[roles.increment.position]["kind"]["Assign"][1]
                    ["BinaryOp"][1]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] =
                    json!(9_000);
            },
            "exact primitive Copy provenance",
        );
        refusal(
            "forged next_id Copy proof",
            &data,
            |p| {
                root(p, declaration)[roles.next_id.site.position]["kind"]["Assign"][1]["Use"][0]
                    ["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] = json!(9_000);
            },
            "exact primitive Copy provenance",
        );
        refusal(
            "reordered saved task fields",
            &data,
            |p| {
                traversal(p,declaration,&roles)[roles.row.position]["kind"]["Assign"][1]["Aggregate"][1]
                .as_array_mut().unwrap().swap(0,1);
            },
            "data flow mismatch",
        );
        refusal(
            "changed array append activation",
            &data,
            |p| {
                traversal(p, declaration, &roles)[roles.reservation.position]["kind"]["Assign"]
                    [1]["Ref"]["kind"] = json!("Mut");
            },
            "data flow mismatch",
        );
        refusal(
            "index failure cleanup reorder",
            &data,
            |p| {
                traversal(p,declaration,&roles)[roles.index.position]["kind"]["Call"]["on_unwind"]
                ["statements"].as_array_mut().unwrap().swap(0,1);
            },
            "original cleanup mismatch",
        );
        refusal(
            "unchecked increment",
            &data,
            |p| {
                traversal(p, declaration, &roles)[roles.increment.position]["kind"]["Assign"][1]
                    ["BinaryOp"][0] = json!({"Add":"Wrap"});
            },
            "data flow mismatch",
        );
        refusal(
            "early tail field observation",
            &data,
            |p| {
                root(p, declaration)
                    .swap(roles.snapshot_version.position, roles.next_id.site.position);
            },
            "source shape mismatch",
        );
        refusal(
            "output move versus copy",
            &data,
            |p| {
                let use_ = &mut root(p, declaration)[roles.terminal_move.position]["kind"]["Assign"]
                    [1]["Use"][0];
                let moved = use_["Move"].clone();
                *use_ = json!({"Copy":[moved,null]});
            },
            "source shape mismatch",
        );

        let mut alternate = data.clone();
        let helper = root(&mut alternate, roles.version_declaration);
        let result = helper
            .iter_mut()
            .find(|row| row["kind"].get("Assign").is_some())
            .unwrap();
        result["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
            [1] = json!("9");
        assert_eq!(witness(&alternate).unwrap().version_value, 9);
    }
}
