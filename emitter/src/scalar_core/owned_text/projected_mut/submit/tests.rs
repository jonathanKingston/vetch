use super::*;
use std::{fs, path::Path};

const BINDINGS: &[u8] = br#"{
    "imports":{
        "prevent_action":["./fixture-host.mjs","prevent_action"],
        "find_field":["./fixture-host.mjs","find_field"],
        "read_value":["./fixture-host.mjs","read_value"],
        "write_value":["./fixture-host.mjs","write_value"],
        "commit_state":["./fixture-host.mjs","commit_state"]
    },
    "host_signatures":{
        "prevent_action":[["u32"],"unit"],"find_field":[["text"],"u32"],
        "read_value":[["u32"],"text"],"write_value":[["u32","text"],"unit"],
        "commit_state":[["u32","bool"],"unit"]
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

fn authority(source: &l::Source, actual: bool) -> Authority<'_> {
    let [
        callee,
        prevent,
        required,
        read_value,
        model_update,
        clear,
        apply,
    ] = if actual {
        [103, 75, 128, 68, 114, 69, 100].map(|id| declared(source, id).unwrap())
    } else {
        [
            "submit",
            "prevent",
            "lookup",
            "value",
            "append_entry",
            "clear_to",
            "apply",
        ]
        .map(|name| named(source, name))
    };
    let nominal = |index: usize| {
        callee.signature["inputs"][index]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
            .as_u64()
            .unwrap() as l::Id
    };
    Authority {
        callee,
        app: nominal(0),
        event: nominal(1),
        model_field: 0,
        prevent,
        required,
        read_value,
        model_update,
        clear,
        apply,
        selector: if actual { ".new-todo" } else { ".entry" },
    }
}

fn records<'a>(source: &'a l::Source, bytes: &[u8], binding: &[u8]) -> RecordContext<'a> {
    let alternate = serde_json::from_slice(bytes).unwrap();
    let capabilities = llbc_emit_js::llbc_host_capabilities::resolve(&alternate, binding).unwrap();
    RecordContext {
        host_regions: capabilities
            .into_iter()
            .map(|cap| (cap.declaration, cap.readonly_regions))
            .collect(),
        owned_text: Intrinsics::identify(source).unwrap(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    }
}

fn replay(path: &Path, binding: &[u8], actual: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let mut context = records(&source, &bytes, binding);
    let witness = check(&source, &context, authority(&source, actual)).unwrap();
    if actual {
        assert_eq!(
            [
                witness.prevent.statement.id,
                witness.required.statement.id,
                witness.value.statement.id,
                witness.changed.id,
                witness.clear.statement.id,
                witness.apply.statement.id,
                witness.release.id
            ],
            [258, 270, 280, 354, 332, 347, 360]
        );
        assert_eq!(witness.append_callee, 114);
    }
    assert_eq!(
        [witness.append.scalar_field, witness.append.vector_field],
        [1, 0]
    );
    assert_eq!(witness.reservation.field, 0);
    assert!(witness.required.host.is_none() && witness.apply.host.is_none());
    cases(&bytes, binding, actual, &witness);
    let mut wrong_scope = authority(&source, actual);
    wrong_scope.app = wrong_scope.event;
    assert!(check(&source, &context, wrong_scope).is_err());
    let mut wrong_literal = authority(&source, actual);
    wrong_literal.selector = ".unmatched";
    assert_eq!(check(&source, &context, wrong_literal), Err(LITERAL.into()));
    context
        .host_regions
        .remove(&witness.value.host.unwrap())
        .unwrap();
    assert!(check(&source, &context, authority(&source, actual)).is_err());
}

#[test]
#[ignore = "requires frozen TodoMVC and independent native/Wasm Submit extractions"]
fn unchanged_and_fresh_submit_source_schedule() {
    let actual = std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap();
    let approved = fs::read(std::env::var_os("LLBC_SUBMIT_BINDINGS_ACTUAL").unwrap()).unwrap();
    replay(Path::new(&actual), &approved, true);
    let fresh = std::env::var_os("LLBC_SUBMIT_WITNESS_FIXTURE").unwrap();
    for profile in ["host", "wasm32"] {
        replay(
            &Path::new(&fresh).join(format!("{profile}.llbc")),
            BINDINGS,
            false,
        );
    }
}

fn function(doc: &mut Value, id: l::Id) -> &mut Value {
    doc["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

fn cases(bytes: &[u8], binding: &[u8], actual: bool, witness: &Witness) {
    let base: Value = serde_json::from_slice(bytes).unwrap();
    let prepare = witness.required.statement.position;
    let prelude_value = witness.value.statement.position;
    let changed = witness.changed.position;
    let clear = witness.clear.statement.position;
    let apply = witness.apply.statement.position;
    let release = witness.release.position;
    let branch = format!("/{changed}/kind/Switch/branches/0/statements");
    let original_rows = base["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|slot| slot.get("Ok"))
        .find(|decl| decl["def_id"] == witness.declaration)
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array()
        .unwrap();
    let mut paths = vec![
        (
            "unapproved prevent",
            format!(
                "/{}/kind/Call/call/func/Regular/kind/Fun",
                witness.prevent.statement.position
            ),
            json!(witness.required.function),
            SOURCE,
        ),
        (
            "different selector carrier",
            format!("/{prepare}/kind/Call/call/args/0/Move/kind/Local"),
            original_rows[prepare - 2]["kind"]["Assign"][0]["kind"]["Local"].clone(),
            SOURCE,
        ),
        (
            "value cleanup returns instead of unwinding",
            format!("/{prelude_value}/kind/Call/on_unwind/statements/2/kind"),
            json!("Return"),
            EDGE,
        ),
        (
            "wrong reservation capture",
            format!(
                "/{}/kind/Assign/1/Ref/place/kind/Projection/1/Field/1",
                witness.reservation.capture
            ),
            json!(77),
            "projected mutable call",
        ),
        (
            "uses unrelated changed result",
            format!("/{}/kind/Assign/1/Use/0/Copy/0/kind/Local", changed - 1),
            json!(2),
            SOURCE,
        ),
        (
            "clear happens on the wrong branch",
            format!("/{changed}/kind/Switch/data/branches/0/1"),
            json!(0),
            SOURCE,
        ),
        (
            "apply refuses a false save",
            format!("{branch}/{apply}/kind/Call/call/args/1/Const/Untagged/kind/Bool"),
            json!(false),
            SOURCE,
        ),
        (
            "reversed calls",
            format!("{branch}/{clear}/kind/Call/call/func/Regular/kind/Fun"),
            json!(witness.apply.function),
            SOURCE,
        ),
        (
            "setter drops different owner",
            format!("{branch}/{clear}/kind/Call/on_unwind/statements/0/kind/Drop/place/kind/Local"),
            json!(2),
            EDGE,
        ),
        (
            "apply double unwind cannot resume",
            format!(
                "{branch}/{apply}/kind/Call/on_unwind/statements/0/kind/Drop/on_unwind/statements/2/kind"
            ),
            json!("UnwindResume"),
            EDGE,
        ),
        (
            "normal release keeps conditional glue",
            format!("/{release}/kind/Drop/kind"),
            json!("Always"),
            EDGE,
        ),
        (
            "normal release ends event before App",
            format!("/{release}/kind/Drop/on_unwind/statements/0/kind/StorageDead"),
            json!(1),
            EDGE,
        ),
    ];
    let normal_region =
        original_rows[release]["kind"]["Drop"]["fn_ptr"]["generics"]["regions"][0].clone();
    paths.push((
        "cleanup must use the exceptional region",
        format!(
            "{branch}/{clear}/kind/Call/on_unwind/statements/0/kind/Drop/fn_ptr/generics/regions/0"
        ),
        normal_region,
        EDGE,
    ));
    let refuses = |mutant: Value, label: &str, reason: &str| {
        let mutated_bytes = serde_json::to_vec(&mutant).unwrap();
        let altered: l::Source = serde_json::from_value(mutant).unwrap();
        let context = records(&altered, &mutated_bytes, binding);
        let outcome = check(&altered, &context, authority(&altered, actual)).unwrap_err();
        assert!(
            outcome.contains(reason),
            "{label}: expected {reason}, found {outcome}"
        );
    };
    for (label, pointer, replacement, reason) in paths {
        let mut mutant = base.clone();
        let raw = function(&mut mutant, witness.declaration);
        let target = raw
            .pointer_mut(&format!("/body/Structured/body/statements{pointer}"))
            .unwrap();
        assert_ne!(*target, replacement, "{label}");
        *target = replacement;
        refuses(mutant, label, reason);
    }
    let mut mutant = base.clone();
    let caller = function(&mut mutant, witness.declaration);
    let rows = caller["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let mut effect = rows[changed]["kind"]["Switch"]["branches"][0]["statements"][clear].clone();
    effect["id"] = json!(88_000);
    rows[changed]["kind"]["Switch"]["branches"][1]["statements"]
        .as_array_mut()
        .unwrap()
        .push(effect);
    refuses(mutant, "false branch effect", SOURCE);

    let mut mutant = base.clone();
    let bind = function(&mut mutant, witness.append_callee);
    assert!(alter_increment(&mut bind["body"], witness.append.increment));
    refuses(
        mutant,
        "wrapping increment behind checked activation",
        "external append/increment source schedule mismatch",
    );

    let mut mutant = base.clone();
    let promoted_id =
        original_rows[prepare - 2]["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Global"]["id"]
            .clone();
    let global = mutant["translated"]["global_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|declaration| declaration["def_id"] == promoted_id)
        .unwrap();
    let content = global["value"]["Untagged"]["kind"]["Str"].as_str().unwrap();
    global["value"]["Untagged"]["kind"]["Str"] = json!("?".repeat(content.len()));
    refuses(mutant, "same-width unauthorized selector", LITERAL);

    let mut mutant = base.clone();
    let borrow = function(&mut mutant, witness.declaration)
        .pointer_mut(&format!(
            "/body/Structured/body/statements{branch}/{}/kind/Assign/1/Ref",
            clear - 2
        ))
        .unwrap();
    let clear_promoted = borrow["place"]["kind"]["Global"]["id"].clone();
    borrow["ptr_metadata"]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = json!("1");
    let global = mutant["translated"]["global_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|declaration| declaration["def_id"] == clear_promoted)
        .unwrap();
    global["value"]["Untagged"]["kind"]["Str"] = json!("x");
    global["ptr_metadata"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = json!("1");
    refuses(mutant, "nonempty clear with valid byte metadata", LITERAL);
}

fn alter_increment(value: &mut Value, statement: u64) -> bool {
    if value["id"] == statement && value.pointer("/kind/Assign/1/BinaryOp/0/Add").is_some() {
        value["kind"]["Assign"][1]["BinaryOp"][0]["Add"] = json!("Wrap");
        return true;
    }
    match value {
        Value::Object(fields) => fields
            .values_mut()
            .any(|child| alter_increment(child, statement)),
        Value::Array(children) => children
            .iter_mut()
            .any(|child| alter_increment(child, statement)),
        _ => false,
    }
}
