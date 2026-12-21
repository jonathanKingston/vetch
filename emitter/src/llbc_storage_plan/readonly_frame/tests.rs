use super::*;
use crate::scalar_core::{RecordContext, fieldless_enums, owned_text, readonly_host_leaf, vectors};

fn check_source(input: &Value, bindings: &[u8], symbol: &str) -> Result<()> {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    // The library resolver checks the same pinned declarations and table even
    // when this module is compiled by the legacy CLI's test crate.
    let host_source = serde_json::from_value(input.clone()).unwrap();
    let hosts = llbc_emit_js::llbc_host_capabilities::resolve(&host_source, bindings)?;
    let declarations: BTreeMap<_, _> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .map(|decl| (decl.def_id, decl))
        .collect();
    let types: BTreeMap<_, _> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|decl| (decl.def_id, decl))
        .collect();
    let option = l::option_schema::identify(&source)?;
    let mut records = RecordContext {
        host_regions: hosts
            .iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        owned_text: owned_text::Intrinsics::identify(&source)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        enums: fieldless_enums::Enums::identify(&source),
        option_declaration: option.and_then(|id| types.get(&id).copied()),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|global| (global.def_id, global))
            .collect(),
        shared_profile: Some(source.translated.pointer_width()?),
        ..Default::default()
    };
    records.readonly_host_leaves = declarations
        .values()
        .filter_map(|decl| {
            readonly_host_leaf::check(&source, decl, &records)
                .ok()
                .map(|leaf| (decl.def_id, leaf))
        })
        .collect();
    let declaration = *declarations
        .values()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(symbol))
        .unwrap();
    let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone()).unwrap()
    else {
        unreachable!()
    };
    let panic =
        literal_panic::Plan::build(&body, &source, &declaration.body, &declarations, &records)?;
    let erased = body
        .locals
        .locals
        .iter()
        .filter_map(|local| panic.erased_local(local.index).then_some(local.index))
        .collect();
    let field_types = FieldTypes::shared(&records);
    let scope = split::Scope::for_body(
        &body,
        &declaration.body,
        None,
        &BTreeSet::new(),
        field_types,
        None,
        &erased,
    )?;
    let (inputs, result) = signature_with(declaration, field_types)?;
    let mut plan = FunctionPlan::empty(declaration.def_id, inputs, result);
    let mut layouts = BTreeMap::new();
    for shape in scope.locals.values() {
        if let Shape::Record(id) | Shape::OptionalRecord(id) | Shape::Reference { record: id, .. } =
            shape
        {
            collect_layout(*id, &types, &mut layouts, field_types)?;
        }
    }
    check(
        &scope,
        &layouts,
        &declarations,
        &mut plan,
        declaration,
        &panic,
        &body,
    )
}

#[test]
#[ignore = "requires pinned unchanged TodoMVC LLBC and its checked DOM bindings"]
fn actual_readonly_frame_and_consumed_loan_refusal() {
    let input: Value = serde_json::from_slice(
        &std::fs::read(std::env::var_os("LLBC_READONLY_FRAME_ACTUAL").unwrap()).unwrap(),
    )
    .unwrap();
    let bindings =
        std::fs::read(std::env::var_os("LLBC_READONLY_FRAME_BINDINGS").unwrap()).unwrap();
    for symbol in ["reconcile_row", "update_row", "child", "new_row"] {
        check_source(&input, &bindings, symbol).unwrap_or_else(|error| panic!("{symbol}: {error}"));
    }
    let mut changed = input.clone();
    let reconcile = changed["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| {
            decl["item_meta"]["name"]
                .pointer("/Untagged/elem")
                .is_some_and(|part| part["Ident"][0] == "reconcile_row")
        })
        .unwrap();
    let body = &mut reconcile["body"]["Structured"]["body"]["statements"];
    let loop_ = body
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|stmt| stmt["kind"].get("Loop").is_some())
        .unwrap();
    let branch = loop_["kind"]["Loop"]["statements"][0]["kind"]["Switch"]["branches"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|arm| {
            arm["statements"]
                .as_array()
                .unwrap()
                .iter()
                .any(|stmt| stmt["kind"].get("Call").is_some())
        })
        .unwrap();
    let statements = branch["statements"].as_array_mut().unwrap();
    let call = statements
        .iter()
        .position(|stmt| stmt["kind"].get("Call").is_some())
        .unwrap();
    let moved = statements[call]["kind"]["Call"]["call"]["args"][0]["Move"].clone();
    assert!(moved.is_object());
    statements.insert(
        call + 1,
        serde_json::json!({"kind":{"Borrowck":{"FakeRead":moved}}}),
    );
    assert_eq!(
        check_source(&changed, &bindings, "reconcile_row").unwrap_err(),
        "readonly frame cannot observe an already consumed loan"
    );
}
