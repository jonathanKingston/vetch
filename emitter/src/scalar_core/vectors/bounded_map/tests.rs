use super::*;
use llbc_emit_js::sha256_hex;
use std::{fs, path::Path};

fn witness(input: &Value, name: &str) -> Result<Witness> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let declaration = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap();
    check(
        &source,
        declaration,
        &Intrinsics::identify(&source)?,
        &owned_text::Intrinsics::identify(&source)?,
    )
}

fn replace_statement(
    block: &mut Value,
    statement: l::Id,
    update: &mut impl FnMut(&mut Value),
) -> bool {
    for row in block["statements"].as_array_mut().unwrap() {
        if row["id"] == statement {
            update(&mut row["kind"]);
            return true;
        }
        if let Some(loop_) = row["kind"].get_mut("Loop")
            && replace_statement(loop_, statement, update)
        {
            return true;
        }
    }
    false
}

fn change(input: &Value, statement: l::Id, mut update: impl FnMut(&mut Value), expected: &str) {
    let mut changed = input.clone();
    let declarations = changed["translated"]["fun_decls"].as_array_mut().unwrap();
    let declaration = declarations
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|d| {
            d["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == "snapshot")
        })
        .unwrap();
    assert!(replace_statement(
        &mut declaration["body"]["Structured"]["body"],
        statement,
        &mut update
    ));
    assert_eq!(witness(&changed, "snapshot").unwrap_err(), expected);
}

fn fresh_statement_ids(row: &mut Value, next: &mut u64) {
    match row {
        Value::Object(object) => {
            if object.contains_key("comments_before")
                && let Some(id) = object.get_mut("id")
            {
                *id = json!(*next);
                *next += 1;
            }
            for child in object.values_mut() {
                fresh_statement_ids(child, next);
            }
        }
        Value::Array(rows) => {
            for row in rows {
                fresh_statement_ids(row, next);
            }
        }
        _ => {}
    }
}

fn common(input: &Value) -> Witness {
    let proof = witness(input, "snapshot").unwrap();
    assert_eq!(proof.input, (1, 0));
    assert_eq!((proof.output, proof.counter), (2, 3));
    assert!(proof.length.position < proof.index.position);
    assert!(proof.index.position < proof.reservation.position);
    assert!(proof.reservation.position < proof.title_view.position);
    assert!(proof.title_view.position < proof.title_copy.position);
    assert!(proof.title_copy.position < proof.append.position);
    assert!(proof.append.position < proof.increment.position);
    change(
        input,
        proof.increment.statement_id,
        |k| {
            k["Assign"][1]["BinaryOp"][2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] =
                json!("2");
        },
        FLOW,
    );
    change(
        input,
        proof.increment.statement_id,
        |k| k["Assign"][1]["BinaryOp"][0] = json!({"Add":"Wrap"}),
        FLOW,
    );
    change(
        input,
        proof.length.statement_id,
        |k| {
            k["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]["statements"][2]
                ["kind"] = json!("UnwindResume");
        },
        CLEANUP,
    );
    change(
        input,
        proof.index.statement_id,
        |k| {
            k["Call"]["call"]["args"][1]["Move"]["kind"]["Local"] = json!(proof.counter);
        },
        FLOW,
    );
    change(
        input,
        proof.append.statement_id,
        |k| {
            k["Call"]["on_unwind"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(0, 1);
        },
        CLEANUP,
    );
    change(
        input,
        proof.terminal_move.statement_id,
        |k| k["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] = json!(0),
        FLOW,
    );
    change(
        input,
        proof.reservation.statement_id,
        |k| {
            k["Assign"][1]["Ref"]["kind"] = json!("Mut");
        },
        FLOW,
    );
    change(
        input,
        proof.title_copy.statement_id,
        |k| {
            k["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = json!(0);
        },
        FLOW,
    );
    change(
        input,
        proof.traversal.statement_id,
        |k| {
            let steps = k["Loop"]["statements"].as_array_mut().unwrap();
            steps.last_mut().unwrap()["kind"]["Continue"] = json!(1);
        },
        FLOW,
    );
    change(
        input,
        proof.traversal.statement_id,
        |k| {
            let steps = k["Loop"]["statements"].as_array_mut().unwrap();
            let mut append = steps
                .iter()
                .find(|row| row["id"] == proof.append.statement_id)
                .cloned()
                .unwrap();
            let end = steps.len() - 1;
            fresh_statement_ids(&mut append, &mut 100_000);
            steps.insert(end, append);
        },
        SHAPE,
    );
    change(
        input,
        proof.traversal.statement_id,
        |loop_| {
            let steps = loop_["Loop"]["statements"].as_array_mut().unwrap();
            let guard = steps
                .iter_mut()
                .find(|row| row["kind"]["Assign"][1]["BinaryOp"][0] == "Lt")
                .unwrap();
            guard["kind"]["Assign"][1]["BinaryOp"][0] = json!("Le");
        },
        FLOW,
    );

    change(
        input,
        proof.drop_title.statement_id,
        |kind| {
            kind["Drop"]["kind"] = json!("Precise");
        },
        CLEANUP,
    );
    change(
        input,
        proof.drop_moved.statement_id,
        |kind| {
            kind["Drop"]["on_unwind"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(1, 2);
        },
        CLEANUP,
    );
    change(
        input,
        proof.row.statement_id,
        |kind| {
            let title = &mut kind["Assign"][1]["Aggregate"][1][2];
            let source = title["Move"].clone();
            *title = json!({"Copy":[source,null]});
        },
        FLOW,
    );
    let mut narrow = input.clone();
    narrow["translated"]["target_information"][0]["value"]["target_pointer_size"] = json!(2);
    assert_eq!(
        witness(&narrow, "snapshot").unwrap_err(),
        "shared LLBC supports only 4/8-byte target pointers"
    );
    proof
}

#[test]
#[ignore = "requires the exact retained full TodoMVC LLBC"]
fn unchanged_todomvc_snapshot_roles() {
    let encoded = fs::read(std::env::var_os("LLBC_BOUNDED_VEC_ACTUAL").unwrap()).unwrap();
    assert_eq!(
        sha256_hex(&encoded),
        "079a2d0fa9c6e0ea2f4b9efd59cfb6d1ddbde3ec854da9b47221b26af444aeba"
    );
    let input = serde_json::from_slice(&encoded).unwrap();
    let proof = common(&input);
    assert_eq!(
        [
            proof.initializer.statement_id,
            proof.traversal.statement_id,
            proof.length.statement_id,
            proof.index.statement_id,
            proof.title_view.statement_id,
            proof.title_copy.statement_id,
            proof.reservation.statement_id,
            proof.append.statement_id,
            proof.increment.statement_id,
            proof.terminal_move.statement_id,
        ],
        [3019, 3153, 3043, 3069, 3095, 3106, 3076, 3141, 3145, 3175]
    );
}

#[test]
#[ignore = "requires the fresh pinned Charon host and wasm32 extractions"]
fn fresh_traversal_roles() {
    let location = std::env::var_os("LLBC_BOUNDED_VEC_FIXTURE").unwrap();
    for target in ["host", "wasm32"] {
        let path = Path::new(&location).join(format!("{target}.llbc"));
        let input = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        assert_eq!(
            common(&input).pointer_width,
            if target == "host" {
                core_ir::PointerWidth::Bits64
            } else {
                core_ir::PointerWidth::Bits32
            }
        );
    }
}
