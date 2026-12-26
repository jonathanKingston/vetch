use super::*;
use std::{fs, path::Path};

fn source(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn function(document: &Value, name: &str) -> l::Id {
    document["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|slot| slot.get("Ok"))
        .find(|entry| {
            entry["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()["def_id"]
        .as_u64()
        .unwrap() as l::Id
}

fn run(doc: &Value, caller: l::Id, capture: usize, callee: l::Id) -> Result<Sites> {
    let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
    check(&source, caller, capture, callee)
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn retained_submit_captures_model_after_the_three_effects() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap();
    let document = source(Path::new(&path));
    let statements =
        document["translated"]["fun_decls"][103]["Ok"]["body"]["Structured"]["body"]["statements"]
            .as_array()
            .unwrap();
    let capture = statements.iter().position(|row| row["id"] == 286).unwrap();
    let sites = run(&document, 103, capture, 114).unwrap();
    assert_eq!(sites.field, 0);
    assert_eq!(sites.parent, 1);
    assert_eq!(statements[sites.reserve]["id"], 287);
    assert_eq!(statements[sites.string_view]["id"], 299);
    assert_eq!(statements[sites.activate]["id"], 309);
    assert_eq!(statements[sites.end - 1]["id"], 314);
    let calls: Vec<_> = statements[..sites.capture]
        .iter()
        .filter_map(|row| row["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"].as_u64())
        .collect();
    assert_eq!(calls, [75, 128, 68]);
}

#[test]
#[ignore = "requires pinned Charon extraction of the Rust projected reservation fixture"]
fn fresh_projected_reservation_refuses_forged_places_cleanup_and_scope() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_FIXTURE").unwrap();
    let mut document = source(Path::new(&path));
    let caller = function(&document, "submit");
    let callee = function(&document, "change");
    let rows_path = format!("/translated/fun_decls/{caller}/Ok/body/Structured/body/statements");
    let rows = document.pointer(&rows_path).unwrap().as_array().unwrap();
    let capture = rows
        .iter()
        .position(|row| {
            row["kind"]["Assign"][1]["Ref"]["kind"] == "Mut"
                && row["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]
                    .get("Field")
                    .is_some()
        })
        .unwrap();
    let sites = run(&document, caller, capture, callee).unwrap();
    let controls = [
        (
            capture,
            "/kind/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(99),
        ),
        (
            capture,
            "/kind/Assign/1/Ref/ptr_metadata/Const/Untagged/kind/Adt/0",
            json!(1),
        ),
        (sites.reserve, "/kind/Assign/1/Ref/kind", json!("Mut")),
        (
            sites.string_view,
            "/kind/Call/call/func/Regular/generics/regions/0/Body",
            json!(10000),
        ),
        (
            sites.string_view,
            "/kind/Call/on_unwind/statements/1/kind/StorageDead",
            json!(1),
        ),
        (
            sites.activate,
            "/kind/Call/on_unwind/statements/0/kind/Drop/kind",
            json!("Always"),
        ),
        (
            sites.activate,
            "/kind/Call/on_unwind/statements/0/kind/Drop/on_unwind/statements/2/kind",
            json!("UnwindResume"),
        ),
        (
            sites.activate,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(99999),
        ),
        (sites.end - 1, "/kind", json!({"StorageDead":1})),
    ];
    for (row, path, value) in controls {
        let pointer = format!("{rows_path}/{row}{path}");
        let old = std::mem::replace(document.pointer_mut(&pointer).unwrap(), value);
        assert!(
            run(&document, caller, capture, callee).is_err(),
            "{pointer}"
        );
        *document.pointer_mut(&pointer).unwrap() = old;
    }
    let title_death = format!("{rows_path}/{}/kind", capture - 4);
    let title =
        document.pointer(&title_death).unwrap()["Borrowck"]["FakeRead"]["kind"]["Local"].clone();
    assert!(title.is_number());
    let old = std::mem::replace(
        document.pointer_mut(&title_death).unwrap(),
        json!({"StorageDead":title}),
    );
    assert_eq!(run(&document, caller, capture, callee), Err(ESCAPE.into()));
    *document.pointer_mut(&title_death).unwrap() = old;

    let capture_place = document
        .pointer(&format!("{rows_path}/{capture}/kind/Assign/0"))
        .unwrap()
        .clone();
    document
        .pointer_mut(&rows_path)
        .unwrap()
        .as_array_mut()
        .unwrap()
        .insert(
            sites.end,
            json!({"kind":{"Borrowck":{"FakeRead":capture_place}}}),
        );
    assert_eq!(run(&document, caller, capture, callee), Err(ESCAPE.into()));
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn model_add_schedule_matches_original_observations_and_refuses_changed_order_or_values() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap();
    let document = source(Path::new(&path));
    let decode = |doc: &Value| -> l::Source { serde_json::from_value(doc.clone()).unwrap() };
    let expected = schedule::Schedule {
        scalar_field: 1,
        vector_field: 0,
        trim: 1936,
        empty: 1947,
        guard_read: 1953,
        guard_equals_max: 1954,
        element_read: 1962,
        capture_vector: 1966,
        own_text: 1977,
        construct: 1979,
        append: 2001,
        increment: 2005,
        write: 2007,
    };
    assert_eq!(schedule::check_body(&decode(&document), 114), Ok(expected));
    let mut modified = document.clone();
    let body = "/translated/fun_decls/114/Ok/body/Structured/body/statements";
    let guarded = format!("{body}/12/kind/Switch/branches/1/statements");
    let mutate = format!("{guarded}/5/kind/Switch/branches/1/statements");
    let controls = [
        (format!("{guarded}/4/kind/Assign/1/BinaryOp/0"), json!("Ne")),
        (format!("{guarded}/5/kind/Switch/data/fallback"), json!(1)),
        (
            format!("{mutate}/8/kind/Assign/1/Ref/kind"),
            json!("Shared"),
        ),
        (
            format!("{mutate}/17/kind/Assign/1/Aggregate/1/0/Move/kind/Local"),
            json!(8),
        ),
        (
            format!("{mutate}/21/kind/Call/call/func/Regular/kind/Fun"),
            json!(114),
        ),
        (
            format!("{mutate}/25/kind/Assign/1/BinaryOp/0/Add"),
            json!("Wrap"),
        ),
        (
            format!("{mutate}/25/kind/Assign/1/BinaryOp/1/Copy/0/kind"),
            json!({"Local":9}),
        ),
        (
            format!("{mutate}/26/kind/Assign/0/kind/Projection/1/Field/1"),
            json!(0),
        ),
    ];
    for (pointer, now) in controls {
        let old = std::mem::replace(modified.pointer_mut(&pointer).unwrap(), now);
        assert!(
            schedule::check_body(&decode(&modified), 114).is_err(),
            "{pointer}"
        );
        *modified.pointer_mut(&pointer).unwrap() = old;
    }
    for pair in [(4, 8), (21, 25), (25, 26)] {
        modified
            .pointer_mut(&mutate)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
        assert!(
            schedule::check_body(&decode(&modified), 114).is_err(),
            "reordered {pair:?}"
        );
        modified
            .pointer_mut(&mutate)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(pair.0, pair.1);
    }
}

#[test]
#[ignore = "requires pinned Charon extraction of the Rust projected reservation fixture"]
fn fresh_model_schedule_matches_both_target_profiles() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_FIXTURE").unwrap();
    let input = source(Path::new(&path));
    let callee = function(&input, "change");
    let source: l::Source = serde_json::from_value(input).unwrap();
    let witness = schedule::check_body(&source, callee).unwrap();
    assert_eq!((witness.scalar_field, witness.vector_field), (1, 0));
    assert!(witness.element_read < witness.capture_vector);
    assert!(witness.append < witness.increment);
    assert!(witness.increment < witness.write);
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn model_add_cleanup_refuses_early_death_duplicate_drop_and_wrong_termination() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap();
    let mut document = source(Path::new(&path));
    let verify = |doc: &Value| {
        let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
        schedule::check_body(&source, 114)
    };
    assert!(verify(&document).is_ok());
    let root = "/translated/fun_decls/114/Ok/body/Structured/body/statements";
    let branch =
        format!("{root}/12/kind/Switch/branches/1/statements/5/kind/Switch/branches/1/statements");
    let append = format!("{branch}/21/kind/Call/on_unwind/statements");
    let release = format!("{branch}/18/kind/Drop/on_unwind/statements");
    let prep = |row| format!("{root}/{row}/kind/Call/on_unwind/statements");
    let controls = [
        (format!("{}/0/kind", prep(5)), json!({"StorageDead":14})),
        (format!("{}/2/kind", prep(11)), json!({"StorageDead":12})),
        (
            format!("{branch}/15/kind/Call/on_unwind/statements/3/kind"),
            json!("Return"),
        ),
        (format!("{branch}/20/kind"), json!({"StorageDead":12})), // Before append.
        (format!("{branch}/19/kind"), json!({"StorageDead":11})), // Retire the wrong loan.
        (format!("{branch}/22/kind"), json!({"StorageLive":12})), // After appending.
        (
            format!("{append}/0/kind/Drop/place/kind"),
            json!({"Local":14}),
        ),
        (format!("{append}/0/kind/Drop/fn_ptr/kind/Fun"), json!(196)),
        (
            format!("{append}/0/kind/Drop/on_unwind/statements/3/kind/UnwindTerminate/1/id"),
            json!(114),
        ),
        (
            format!("{release}/0/kind/Drop/on_unwind/statements/1/kind"),
            json!({"StorageDead":1}),
        ),
        (format!("{release}/1/kind"), json!({"StorageDead":12})),
        (format!("{append}/3/kind"), json!({"StorageDead":2})),
    ];
    for (path, replacement) in controls {
        let original = std::mem::replace(document.pointer_mut(&path).unwrap(), replacement);
        assert!(verify(&document).is_err(), "{path}");
        *document.pointer_mut(&path).unwrap() = original;
    }
    let statements = document
        .pointer_mut(&append)
        .unwrap()
        .as_array_mut()
        .unwrap();
    statements.insert(1, statements[0].clone());
    assert!(verify(&document).is_err());
}
