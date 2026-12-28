use super::*;
use crate::scalar_core::vectors::bounded_map::conditional_map::SelectorCase;
use serde_json::json;
use std::{fs, path::PathBuf, ptr};

fn input(path: PathBuf) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn selected(source: &l::Source) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("view"))
        .unwrap()
}

fn witness(data: &Value) -> Result<Conditional> {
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

fn root(data: &mut Value, id: l::Id) -> &mut Vec<Value> {
    function(data, id)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn traversal<'a>(data: &'a mut Value, id: l::Id, roles: &Conditional) -> &'a mut Vec<Value> {
    root(data, id)[roles.traversal.position]["kind"]["Loop"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn refusal(name: &str, data: &Value, edit: impl FnOnce(&mut Value), reason: &str) {
    let mut forged = data.clone();
    edit(&mut forged);
    let result = witness(&forged).unwrap_err();
    assert!(result.contains(reason), "{name}: {result}");
}

#[test]
#[ignore = "requires exact retained unchanged TodoMVC LLBC"]
fn live_view_unchanged_inventory_keeps_distinct_observations() {
    let data = input(PathBuf::from(
        std::env::var_os("LLBC_LIVE_VIEW_ACTUAL").unwrap(),
    ));
    let roles = witness(&data).unwrap();
    assert_eq!(roles.input, (1, 0));
    assert_eq!(
        [
            roles.model,
            roles.task,
            roles.output_type,
            roles.filter_type
        ],
        [22, 19, 23, 20]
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
            roles.element_loan.statement_id,
        ],
        [2815, 2819, 2833, 2835, 2838, 2844, 2848, 2863, 2866]
    );
    assert_eq!(
        (roles.completion.field, roles.completion.site.statement_id),
        (1, 2870)
    );
    assert_eq!(
        [
            roles.active_switch.statement_id,
            roles.active_increment.statement_id,
            roles.active_advance.statement_id,
            roles.enum_mention.statement_id,
            roles.enum_switch.statement_id,
            roles.read_show.statement_id,
            roles.selection_switch.statement_id,
        ],
        [2877, 2872, 2874, 2881, 2892, 2896, 2945]
    );
    let [all, active, completed] = roles.cases.as_slice() else {
        panic!("expected the original selector arms")
    };
    assert_eq!([all.tag, active.tag, completed.tag], [0, 1, 2]);
    assert_eq!(all.action, SelectorAction::Constant(true));
    assert!(
        matches!(active.action, SelectorAction::NegateDone { read, negate } if (read.statement_id, negate.statement_id) == (2886, 2887))
    );
    assert!(
        matches!(completed.action, SelectorAction::ReadDone(read) if read.statement_id == 2890)
    );
    assert_eq!(roles.clone.declaration, 123);
    assert_eq!(
        roles
            .clone
            .fields
            .map(|field| (field.field, field.site.statement_id)),
        [(0, 2766), (1, 2768), (2, 2772)]
    );
    assert_eq!(
        [
            roles.reservation.statement_id,
            roles.clone_loan.statement_id,
            roles.clone_call.statement_id,
            roles.clone.title_view.statement_id,
            roles.clone.title_copy.statement_id,
            roles.clone.construct.statement_id,
            roles.clone.drop_moved.statement_id,
            roles.append.statement_id,
            roles.increment.statement_id,
            roles.advance.statement_id,
        ],
        [2899, 2902, 2916, 2775, 2779, 2781, 2784, 2938, 2948, 2950]
    );
    assert_eq!(
        (
            roles.tail_selector.field,
            roles.tail_selector.site.statement_id
        ),
        (2, 2972)
    );
    assert_eq!(
        [
            roles.terminal_move.statement_id,
            roles.read_active.statement_id,
            roles.read_total.statement_id,
            roles.result.statement_id,
            roles.drop_moved.statement_id,
            roles.drop_output.statement_id,
        ],
        [2966, 2968, 2970, 2973, 2990, 3000]
    );
}

#[test]
#[ignore = "requires fresh genuine pinned host and wasm32 view/Drop fixture outputs"]
fn live_view_refuses_changed_provenance_effects_and_control_flow() {
    let stage = PathBuf::from(std::env::var_os("LLBC_LIVE_VIEW_FIXTURE").unwrap());
    for (target, width) in [
        ("host", core_ir::PointerWidth::Bits64),
        ("wasm32", core_ir::PointerWidth::Bits32),
    ] {
        let data = input(stage.join(format!("{target}.llbc")));
        let roles = witness(&data).unwrap();
        let source: l::Source = serde_json::from_value(data.clone()).unwrap();
        let other: l::Source = serde_json::from_value(data.clone()).unwrap();
        assert_eq!(
            certify(&source, selected(&other)).err().as_deref(),
            Some("live view requires its original unique LLBC declaration")
        );
        let id = selected(&source).def_id;
        assert_eq!(roles.pointer_width, width);
        assert_eq!(roles.clone.fields.map(|place| place.field), [0, 1, 2]);
        let active = roles
            .cases
            .iter()
            .copied()
            .find(|case| case.tag == 7)
            .unwrap();
        let SelectorCase {
            action:
                SelectorAction::NegateDone {
                    read: active_read,
                    negate,
                },
            ..
        } = active
        else {
            panic!("fresh active case must negate a fresh done read");
        };
        assert!(
            roles
                .cases
                .iter()
                .any(|case| case.tag == 17 && case.action == SelectorAction::Constant(true))
        );
        assert!(
            roles
                .cases
                .iter()
                .any(|case| case.tag == 9000 && matches!(case.action, SelectorAction::ReadDone(_)))
        );
        assert!(witness(&input(stage.join(format!("{target}-drop.llbc")))).is_err());

        refusal(
            "duplicate source declaration",
            &data,
            |p| {
                let duplicate = function(p, id).clone();
                p["translated"]["fun_decls"]
                    .as_array_mut()
                    .unwrap()
                    .push(serde_json::json!({"Ok":duplicate}));
            },
            "original unique LLBC declaration",
        );
        refusal(
            "different same-type Vec field",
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
                let ordinal = fields.len();
                let mut field = fields[roles.input.1].clone();
                field["name"] = json!("second_tasks");
                fields.push(field);
                traversal(p, id, &roles)[roles.index_loan.position]["kind"]["Assign"][1]["Ref"]["place"]
                    ["kind"]["Projection"][1]["Field"][1] = json!(ordinal);
            },
            "data flow mismatch",
        );
        refusal(
            "reuse earlier Vec length receiver at index",
            &data,
            |p| {
                let steps = traversal(p, id, &roles);
                let loan = steps[roles.length_loan.position]["kind"]["Assign"][0].clone();
                steps[roles.index.position]["kind"]["Call"]["call"]["args"][0] =
                    json!({"Move":loan});
            },
            "data flow mismatch",
        );
        refusal(
            "selecting path uses cached completion",
            &data,
            |p| {
                let steps = traversal(p, id, &roles);
                let saved = steps[roles.completion.site.position]["kind"]["Assign"][0].clone();
                steps[roles.enum_switch.position]["kind"]["Switch"]["branches"][active.branch]["statements"]
                    [active_read.position]["kind"]["Assign"][1]["Use"][0]["Copy"][0] = saved;
            },
            "data flow mismatch",
        );
        refusal(
            "altered selector test",
            &data,
            |p| {
                traversal(p, id, &roles)[roles.enum_switch.position]["kind"]["Switch"]["branches"]
                    [active.branch]["statements"][negate.position]["kind"]["Assign"][1]["UnaryOp"]
                    [0] = json!("Neg");
            },
            "data flow mismatch",
        );
        refusal(
            "selector gets default",
            &data,
            |p| {
                traversal(p, id, &roles)[roles.enum_switch.position]["kind"]["Switch"]["data"]["fallback"] =
                    json!(0);
            },
            "data flow mismatch",
        );
        refusal(
            "selector reuses discriminant",
            &data,
            |p| {
                let branches =
                    traversal(p, id, &roles)[roles.enum_switch.position]["kind"]["Switch"]["data"]
                        ["branches"]
                        .as_array_mut()
                        .unwrap();
                branches[1][0] = branches[0][0].clone();
            },
            "data flow mismatch",
        );
        refusal(
            "forged primitive completion Copy",
            &data,
            |p| {
                traversal(p, id, &roles)[roles.completion.site.position]["kind"]["Assign"][1]["Use"]
                    [0]["Copy"][1] = Value::Null;
            },
            "exact primitive Copy provenance",
        );
        refusal(
            "forged active increment Copy",
            &data,
            |p| {
                traversal(p, id, &roles)[roles.active_switch.position]["kind"]["Switch"]["branches"]
                    [1]["statements"][roles.active_increment.position]["kind"]["Assign"][1]["BinaryOp"]
                    [1]["Copy"][1] = Value::Null;
            },
            "exact primitive Copy provenance",
        );
        refusal(
            "changed clone effect order",
            &data,
            |p| {
                root(p, roles.clone.declaration).swap(
                    roles.clone.fields[0].site.position,
                    roles.clone.fields[1].site.position,
                );
            },
            "data flow mismatch",
        );
        refusal(
            "forged title method",
            &data,
            |p| {
                let clone = root(p, roles.clone.declaration);
                clone[roles.clone.title_view.position]["kind"]["Call"]["call"]["func"]["Regular"]["kind"] =
                clone[roles.clone.title_copy.position]["kind"]["Call"]["call"]["func"]["Regular"]["kind"].clone();
            },
            "data flow mismatch",
        );
        refusal(
            "tail reread replaces the supplied declaration selector",
            &data,
            |p| {
                let steps = root(p, id);
                steps[roles.tail_selector.site.position]["kind"]["Assign"][1]["Use"][0]["Copy"]
                    [0] = steps[roles.read_total.position]["kind"]["Assign"][0].clone();
            },
            "data flow mismatch",
        );
        refusal(
            "changed returned numeric field order",
            &data,
            |p| {
                root(p, id)[roles.result.position]["kind"]["Assign"][1]["Aggregate"][1]
                    .as_array_mut()
                    .unwrap()
                    .swap(1, 2);
            },
            "data flow mismatch",
        );
        refusal(
            "changed original cleanup order",
            &data,
            |p| {
                traversal(p, id, &roles)[roles.selection_switch.position]["kind"]["Switch"]["branches"][0]
                ["statements"][roles.append.position]["kind"]["Call"]["on_unwind"]["statements"]
                .as_array_mut().unwrap().swap(0, 1);
            },
            "original cleanup mismatch",
        );
    }
}
