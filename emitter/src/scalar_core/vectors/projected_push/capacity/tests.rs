use super::*;
use serde_json::{Value, json};
use std::{fs, path::Path};

fn check(
    input: &Value,
    name: &str,
    ordinary: impl FnMut(CallObligation) -> bool,
) -> Result<Option<Bound>> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let declaration = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap();
    certify(
        &source,
        declaration,
        &Intrinsics::identify(&source)?,
        ordinary,
    )
}

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn func<'a>(input: &'a mut Value, name: &str) -> &'a mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|declaration| {
            declaration["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|entry| entry["Ident"][0] == name)
        })
        .unwrap()
}

fn statements<'a>(input: &'a mut Value, name: &str) -> &'a mut Vec<Value> {
    func(input, name)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn refuses(baseline: &Value, name: &str, mut alter: impl FnMut(&mut Value), expected: &str) {
    let mut document = baseline.clone();
    alter(&mut document);
    assert_eq!(check(&document, name, |_| true).unwrap_err(), expected);
}

#[test]
#[ignore = "requires the exact retained full TodoMVC LLBC"]
fn unchanged_todomvc_has_seven_activations_and_two_ordinary_call_obligations() {
    let input = read(std::env::var_os("LLBC_PROJECTED_PUSH_ACTUAL").unwrap());
    let mut obligations = Vec::new();
    let bound = check(&input, "mount", |call| {
        obligations.push(call);
        // Exercise the source proof with the exact two external premises.
        // Actual checked storage effects are an integration obligation.
        matches!(
            (call.callee, call.argument, call.footprint),
            (99, 0, CallFootprint::DisjointField(0)) | (100, 0, CallFootprint::WholeReadOnly)
        )
    })
    .unwrap()
    .unwrap();
    assert_eq!((bound.owner, bound.field), (8, 2));
    assert_eq!(
        bound.initializer,
        Site {
            position: 20,
            statement_id: 1215
        }
    );
    assert_eq!(
        bound.constructor,
        Site {
            position: 21,
            statement_id: 1216
        }
    );
    let calls = [1375, 1424, 1473, 1522, 1571, 1620, 1666];
    for (i, (site, statement)) in bound.activations.iter().zip(calls).enumerate() {
        assert_eq!(site.statement_id, statement);
        assert_eq!(bound.max_len_before(*site), Some(i as u32));
    }
    assert_eq!(bound.activations.len(), calls.len());
    assert_eq!(
        obligations,
        [
            CallObligation {
                site: Site {
                    position: 33,
                    statement_id: 1249
                },
                callee: 99,
                argument: 0,
                footprint: CallFootprint::DisjointField(0)
            },
            CallObligation {
                site: Site {
                    position: 45,
                    statement_id: 1277
                },
                callee: 100,
                argument: 0,
                footprint: CallFootprint::WholeReadOnly
            },
        ]
    );
    assert_eq!(check(&input, "mount", |_| false).unwrap_err(), CALL_ESCAPE);
    assert_eq!(
        check(&input, "mount", |call| matches!(
            call.footprint,
            CallFootprint::DisjointField(0)
        ))
        .unwrap_err(),
        CALL_ESCAPE,
    );
}

#[test]
#[ignore = "requires fresh pinned Charon host and wasm32 extractions"]
fn fresh_source_capacity_and_exact_refusals() {
    let dir = std::path::PathBuf::from(std::env::var_os("LLBC_PROJECTED_PUSH_FIXTURE").unwrap());
    for profile in ["host", "wasm32"] {
        let input = read(dir.join(format!("{profile}.llbc")));
        let first = check(&input, "append", |_| false).unwrap().unwrap();
        assert_eq!(first.activations.len(), 1);
        assert_eq!(first.max_len_before(first.activations[0]), Some(0));
        assert!(check(&input, "direct", |_| false).unwrap().is_none());
        let mut obligations = Vec::new();
        let audited = check(&input, "audited", |call| {
            obligations.push(call.footprint);
            true
        })
        .unwrap()
        .unwrap();
        assert_eq!(
            obligations,
            [
                CallFootprint::DisjointField(0),
                CallFootprint::WholeReadOnly
            ]
        );
        assert_eq!(audited.activations.len(), 2);
        assert_eq!(audited.max_len_before(audited.activations[0]), Some(0));
        assert_eq!(audited.max_len_before(audited.activations[1]), Some(1));
        assert_eq!(
            check(&input, "audited", |_| false).unwrap_err(),
            CALL_ESCAPE
        );
        assert_eq!(
            check(&input, "from_parameter", |_| true).unwrap_err(),
            INCOMPLETE_ORIGIN
        );

        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                sequence[first.initializer.position]["kind"]["Call"]["call"]["func"]["Regular"]["kind"] =
                    json!({"Fun":999999});
            },
            INCOMPLETE_ORIGIN,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                let mut replacement = sequence[first.constructor.position].clone();
                replacement["id"] = json!(88888);
                sequence.insert(first.constructor.position + 1, replacement);
            },
            OWNER_ESCAPE,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                let mut duplicate = sequence[first.initializer.position].clone();
                duplicate["id"] = json!(88888);
                sequence.insert(first.initializer.position, duplicate);
            },
            INCOMPLETE_ORIGIN,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                let original =
                    sequence[first.constructor.position]["kind"]["Assign"][1]["Aggregate"][1]
                        [first.field]["Move"]
                        .take();
                sequence[first.constructor.position]["kind"]["Assign"][1]["Aggregate"][1]
                    [first.field] = json!({"Copy":[original,null]});
            },
            INCOMPLETE_ORIGIN,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                let mut late = sequence[first.constructor.position].clone();
                late["id"] = json!(88888);
                sequence.insert(first.activations[0].position + 1, late);
            },
            OWNER_ESCAPE,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                let rhs = sequence[first.constructor.position]["kind"]["Assign"][1]["Aggregate"][1]
                    [first.field]
                    .clone();
                let displaced = sequence
                    .iter()
                    .find_map(|s| {
                        let place = &s["kind"]["Assign"][1]["Ref"]["place"];
                        place["kind"]["Projection"]
                            .as_array()
                            .map(|_| place.clone())
                    })
                    .unwrap();
                let mut overwrite = sequence[first.constructor.position].clone();
                overwrite["id"] = json!(88888);
                overwrite["kind"] = json!({"Assign":[displaced,{"Use":[rhs,"Yes"]}]});
                sequence.insert(first.constructor.position + 1, overwrite);
            },
            OWNER_ESCAPE,
        );
        refuses(
            &input,
            "append",
            |changed| {
                let sequence = statements(changed, "append");
                sequence.insert(
                    first.constructor.position + 1,
                    json!({"id":88888,"kind":{"Loop":{"statements":[]}}}),
                );
            },
            "projected Vec capacity requires a straight-line owner scope",
        );
        refuses(
            &input,
            "audited",
            |changed| {
                func(changed, "touch_side")["item_meta"]["is_extern"] = json!(true);
            },
            CALL_ESCAPE,
        );
        refuses(
            &input,
            "audited",
            |changed| {
                let sequence = statements(changed, "audited");
                let disjoint = sequence
                    .iter_mut()
                    .find(|s| {
                        let borrow = &s["kind"]["Assign"][1]["Ref"];
                        borrow["place"]["kind"]["Projection"][1]["Field"][1] == 0
                            && borrow["kind"] == "Mut"
                    })
                    .unwrap();
                let root =
                    disjoint["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0].take();
                disjoint["kind"]["Assign"][1]["Ref"]["place"] = root;
            },
            OWNER_ESCAPE,
        );
        refuses(
            &input,
            "audited",
            |changed| {
                let sequence = statements(changed, "audited");
                let borrow = sequence
                    .iter()
                    .find(|s| {
                        s["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Local"] == audited.owner
                    })
                    .unwrap();
                let mut alias = borrow.clone();
                let slot = alias["kind"]["Assign"][0].clone();
                alias["id"] = json!(88888);
                alias["kind"]["Assign"][1] = json!({"Use":[{"Copy":[slot,null]},"Yes"]});
                sequence.insert(audited.activations[1].position + 1, alias);
            },
            OWNER_ESCAPE,
        );
    }
}
