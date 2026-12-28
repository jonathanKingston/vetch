use super::*;
use crate::scalar_core::{optional_drops, vectors};
use llbc_emit_js::llbc_host_capabilities;
use std::{fs, path::Path};

const HOST_TABLE: &[u8] = br#"{
    "imports":{"dispose_value":["./fixture.mjs","dispose_value"]},
    "host_signatures":{"dispose_value":[["u32"],"unit"]}
}"#;

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn verify(input: &Value, table: &[u8], root: &str) -> Result<Witness> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    // The binary also compiles the decoder. Both test harnesses resolve the
    // same checked declarations through the actual library capability table.
    let authorized_source = serde_json::from_value(input.clone()).unwrap();
    let approved = llbc_host_capabilities::resolve(&authorized_source, table)?;
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(root))
        .unwrap();
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        host_regions: approved
            .into_iter()
            .map(|cap| (cap.declaration, cap.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    check(&source, root, &records)
}

const EFFECTS: [Effect; 6] = [
    Effect::CaptureLengthField,
    Effect::CompareZeroWithLength,
    Effect::CaptureRemovalField,
    Effect::CheckedInPlaceRemoveZero,
    Effect::ObserveRemovedScalar,
    Effect::InvokeCheckedUnaryHost,
];

#[test]
#[ignore = "requires the exact retained TodoMVC LLBC and authorized DOM bindings"]
fn unchanged_unmount_has_two_captures_and_the_original_host_effect() {
    let input = read(std::env::var_os("LLBC_EXTERNAL_REMOVE_ACTUAL").unwrap());
    let binding = fs::read(std::env::var_os("LLBC_EXTERNAL_REMOVE_BINDINGS").unwrap()).unwrap();
    assert_eq!(
        verify(&input, &binding, "unmount").unwrap(),
        Witness {
            function: 111,
            argument: 1,
            record: 17,
            field: 2,
            vector: 26,
            element: 8,
            loop_statement: 1906,
            shared_loan: 4,
            length_borrow: 1877,
            length_declaration: 159,
            length_call: 1881,
            condition: 1883,
            writable_loan: 7,
            remove_borrow: 1891,
            remove_declaration: 160,
            remove_call: 1895,
            removed: 6,
            consume_call: 1900,
            consumer: 76,
            scalar_field: 0,
            scalar_read: 436,
            host: 52,
            host_call: 439,
            effects: EFFECTS,
        }
    );
}

fn raw_function(input: &mut Value, id: l::Id) -> &mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

fn mut_loop(input: &mut Value) -> &mut Vec<Value> {
    raw_function(input,20)["body"]["Structured"]["body"]["statements"][1]["kind"]
        ["Loop"]["statements"].as_array_mut().unwrap()
}

fn refuses(input: &Value, expected: &str, alter: impl FnOnce(&mut Value)) {
    let mut forged = input.clone();
    alter(&mut forged);
    assert_eq!(verify(&forged, HOST_TABLE, "drain").unwrap_err(), expected);
}

#[test]
#[ignore = "requires fresh pinned host/wasm32 fixture and a genuine custom-drop variant"]
fn fresh_nominal_removal_checks_layout_lifetimes_intrinsics_and_host() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_EXTERNAL_REMOVE_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        assert_eq!(
            verify(&input, HOST_TABLE, "drain").unwrap(),
            Witness {
                function: 20,
                argument: 1,
                record: 7,
                field: 1,
                vector: 8,
                element: 6,
                loop_statement: 34,
                shared_loan: 4,
                length_borrow: 5,
                length_declaration: 24,
                length_call: 9,
                condition: 11,
                writable_loan: 7,
                remove_borrow: 19,
                remove_declaration: 25,
                remove_call: 23,
                removed: 6,
                consume_call: 28,
                consumer: 23,
                scalar_field: 1,
                scalar_read: 46,
                host: 22,
                host_call: 49,
                effects: EFFECTS,
            }
        );
        let custom = read(stage.join(format!("{target}-custom-drop.llbc")));
        let custom_error = verify(&custom, HOST_TABLE, "drain").unwrap_err();
        assert_eq!(
            custom_error,
            "external removal refuses a retained element destructor"
        );

        refuses(&input, ROOT, |bad| {
            raw_function(bad, 20)["item_meta"]["attr_info"]["public"] = json!(false);
        });
        refuses(&input, ROOT, |bad| {
            raw_function(bad, 20)["signature"]["inputs"][0]["Untagged"]["Ref"][2] = json!("Shared");
        });
        refuses(&input, REGIONS, |bad| {
            raw_function(bad, 20)["body"]["Structured"]["locals"]["locals"][4]["ty"]["Untagged"]
                ["Ref"][0]["Body"] = json!(9_000);
        });
        refuses(&input, REGIONS, |bad| {
            mut_loop(bad)[13]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"]
                [0]["Body"] = json!(9_000);
        });
        refuses(&input, REGIONS, |bad| {
            mut_loop(bad)[13]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"]
                [0]["Body"] = json!(9);
        });
        refuses(&input, FIELD, |bad| {
            mut_loop(bad)[12]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"]
                [1] = json!(2);
        });
        refuses(&input, FIELD, |bad| {
            mut_loop(bad)[12]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"]
                [0] = json!(0);
        });
        refuses(&input, FIELD, |bad| {
            mut_loop(bad)[12]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]["kind"]
                ["Projection"][0]["kind"]["Local"] = json!(2);
        });
        refuses(&input, FIELD, |bad| {
            mut_loop(bad)[12]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["kind"]
                ["Adt"][0] = json!(0);
        });
        refuses(&input, BODY, |bad| {
            let declaration = raw_function(bad, 20);
            declaration["body"]["Structured"]["body"]["statements"][1]["kind"]["Return"] =
                json!(null);
        });
        refuses(&input, BODY, |bad| {
            mut_loop(bad)[13]["kind"]["Call"]["call"]["args"][1]["Const"]["Untagged"]["kind"]["Integer"]
                ["Unsigned"][1] = json!("1");
        });
        refuses(&input, BODY, |bad| {
            mut_loop(bad)[13]["kind"]["Call"]["call"]["args"][1]["Const"]["Untagged"]["ty"]["Untagged"]
                ["Scalar"]["Integer"]["Unsigned"] = json!("U32");
        });
        refuses(
            &input,
            "external removal requires its exact standard Vec::remove instantiation",
            |bad| {
                mut_loop(bad)[13]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"]
                    [1]["Untagged"]["Adt"]["id"] = json!(9_000);
            },
        );
        refuses(
            &input,
            "external removal requires canonical Vec::len",
            |bad| {
                mut_loop(bad)[4]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] =
                    json!(25);
            },
        );
        refuses(
            &input,
            "Vec::remove declaration identity or signature mismatch",
            |bad| {
                raw_function(bad, 25)["signature"]["is_unsafe"] = json!(true);
            },
        );
        refuses(&input, BODY, |bad| {
            mut_loop(bad)[6]["kind"]["Assign"][1]["BinaryOp"]
                .as_array_mut()
                .unwrap()
                .swap(1, 2);
        });
        refuses(&input, BODY, |bad| {
            mut_loop(bad).swap(14, 15);
        });
        refuses(&input, CLEANUP, |bad| {
            mut_loop(bad)[13]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] = json!({
                "Drop":{"place":{"kind":{"Local":1},"ty":{"Untagged":"Unsupported"}},
                    "fn_ptr":null,"kind":"Conditional","on_unwind":null}
            });
        });
        refuses(&input, CLEANUP, |bad| {
            mut_loop(bad)[15]["kind"]["Call"]["on_unwind"]["statements"][1]["kind"] =
                json!({"UnwindTerminate":["InCleanup",{"id":9_000}]});
        });
        refuses(
            &input,
            "external removal requires its original declaration",
            |bad| {
                raw_function(bad, 23)["body"]["Structured"]["body"]["statements"][4]["kind"]["Call"]
                    ["call"]["func"]["Regular"]["kind"]["Fun"] = json!(9_000);
            },
        );
        refuses(&input, CONSUME, |bad| {
            raw_function(bad, 23)["body"]["Structured"]["body"]["statements"][3]["kind"]["Assign"]
                [1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] = json!(9_000);
        });
        refuses(&input, CONSUME, |bad| {
            raw_function(bad, 23)["body"]["Structured"]["body"]["statements"][3]["kind"]["Assign"]
                [1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1] = json!(0);
        });
        refuses(&input, CLEANUP, |bad| {
            raw_function(bad, 23)["body"]["Structured"]["body"]["statements"][4]["kind"]["Call"]
                ["on_unwind"]["statements"][0]["kind"]["StorageDead"] = json!(3);
        });
    }
}
