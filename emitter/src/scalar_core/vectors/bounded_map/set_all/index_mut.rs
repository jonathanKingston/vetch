//! Source provenance for the one IndexMut call in the closed loop. The
//! existing readonly Vec index validator and backend admissions stay separate.
use super::*;
use crate::scalar_core::byte_slices;

const INDEX: &str =
    "mutable Vec traversal requires its exact standard Vec IndexMut and inherited Index";

pub(in crate::scalar_core::vectors::bounded_map) fn check(
    source: &l::Source,
    vectors: &Intrinsics,
    row: Row<'_>,
    task: &Value,
) -> Result<()> {
    let mut bases = vectors.indices.iter();
    let (&base_id, base_proof) = bases.next().ok_or(INDEX)?;
    base_proof.as_ref().map_err(String::clone)?;
    if bases.next().is_some() {
        return Err(INDEX.into());
    }
    let base = function(source, base_id)?;
    let value = &kind(row)["Call"]["call"];
    let call = &value["func"]["Regular"];
    let target = id(&call["kind"]["Fun"])?;
    let mutation = function(source, target)?;
    check_declaration(source, base, mutation)?;
    let [mut_loan, index_operand] = array(&value["args"])? else {
        return Err(INDEX.into());
    };
    let l::StatementKind::Call(parsed) = parse_statement(row)?.kind else {
        return Err(INDEX.into());
    };
    require(
        parsed.call.safety == "Inherit"
            && matches!(parsed.call.args.as_slice(), [l::Operand::Move(first),l::Operand::Move(last)]
            if matches!(first.kind,l::PlaceKind::Local(_)) && matches!(last.kind,l::PlaceKind::Local(_))),
    )?;
    let usize_ty = tagged(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}}));
    let vector = &mut_loan["Move"]["ty"]["Untagged"]["Ref"][1];
    let element = vectors.element(parsed_type(vector)?.get())?.ok_or(INDEX)?;
    let expected = parsed_type(task)?;
    let (
        l::Untagged::Untagged(l::Type::Adt(element)),
        l::Untagged::Untagged(l::Type::Adt(expected)),
    ) = (element, expected)
    else {
        return Err(INDEX.into());
    };
    require(element == expected && index_operand["Move"]["ty"] == usize_ty)?;

    let slices = byte_slices::identify(source)?;
    let mut slice_indices = source.translated.fun_decls.iter().flatten().filter(|decl| {
        matches!(
            slices.get(&decl.def_id),
            Some(Ok(byte_slices::Intrinsic::Index))
        )
    });
    let concrete = slice_indices.next().ok_or(INDEX)?;
    if slice_indices.next().is_some() {
        return Err(INDEX.into());
    }
    let declared_trait = &base.src["TraitImpl"]["impl_ref"]["generics"]["trait_refs"][0]["skip_binder"]
        ["Untagged"]["trait_decl_ref"]["id"];
    if *declared_trait != concrete.src["TraitImpl"]["trait_ref"]["id"] {
        return Err(INDEX.into());
    }
    let slice_implementation = id(&concrete.src["TraitImpl"]["impl_ref"]["id"])?;
    let alloc = vectors.global_allocator.ok_or(INDEX)?;
    let allocator =
        tagged(json!({"Adt":{"id":alloc,"builtin":null,"generics":arguments(json!([]))}}));
    let slice = tagged(json!({"Slice":[task,null]}));
    let slice_proof = tagged(json!({
        "kind":{"TraitImpl":{"id":slice_implementation,"generics":arguments(json!([task]))}},
        "trait_decl_ref":{"id":declared_trait,"generics":arguments(json!([usize_ty,slice,task]))}
    }));
    let regions = &call["generics"]["regions"];
    require(
        call["generics"]
            == json!({
                "regions":regions,"types":[task,usize_ty,allocator,task],"const_generics":[],
                "trait_refs":[{"regions":[],"outlives":[],"skip_binder":slice_proof}]
            }),
    )
}

pub(crate) fn check_declaration(
    source: &l::Source,
    base: &l::Declaration,
    mutation: &l::Declaration,
) -> Result<()> {
    let base_src = &base.src["TraitImpl"];
    let source_impl = &mutation.src["TraitImpl"];
    let base_trait = id(&base_src["trait_ref"]["id"])?;
    let base_impl = id(&base_src["impl_ref"]["id"])?;
    let inherited_trait = id(&source_impl["trait_ref"]["id"])?;
    let inherited_impl = id(&source_impl["impl_ref"]["id"])?;
    if base.def_id == mutation.def_id
        || base_trait == inherited_trait
        || base_impl == inherited_impl
    {
        return Err(INDEX.into());
    }
    let signature = mutable_signature(&base.signature);
    let mut expected_src = base.src.clone();
    expected_src["TraitImpl"]["impl_ref"]["id"] = json!(inherited_impl);
    expected_src["TraitImpl"]["trait_ref"]["id"] = json!(inherited_trait);
    let path = |decl: &l::Declaration, method: &str| -> Result<Value> {
        match decl.item_meta.name.as_slice() {
            [a, b, l::PathPart::Other(path), m]
                if a.ident() == Some("alloc")
                    && b.ident() == Some("vec")
                    && m.ident() == Some(method) =>
            {
                Ok(without_span(
                    path.clone(),
                    "/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0",
                ))
            }
            _ => Err(INDEX.into()),
        }
    };
    let mut expected_path = path(base, "index")?;
    expected_path["Impl"]["Trait"]["impl_id"] = json!(inherited_impl);
    expected_path["Impl"]["Trait"]["impl_trait"]["Untagged"]["skip_binder"]["id"] =
        json!(inherited_trait);
    require(
        !mutation.item_meta.is_local
            && !mutation.item_meta.is_extern
            && mutation.body == "Opaque"
            && mutation.signature == signature
            && mutation.src == expected_src
            && path(mutation, "index_mut")? == expected_path
            && without_span(
                serde_json::to_value(&mutation.generics).map_err(|_| INDEX)?,
                "/trait_clauses/0",
            ) == without_span(
                serde_json::to_value(&base.generics).map_err(|_| INDEX)?,
                "/trait_clauses/0",
            ),
    )?;

    check_trait(source, base_trait, inherited_trait)?;

    let base_trait_impl = trait_implementation(source, base_impl)?;
    let mutable_impl = trait_implementation(source, inherited_impl)?;
    let [method] = array(&base_trait_impl["methods"])? else {
        return Err(INDEX.into());
    };
    let mut methods = method.clone();
    methods["kind"] = json!({"TraitMethod":[inherited_trait,0]});
    methods["skip_binder"]["id"] = json!(mutation.def_id);
    let expected_inherited = json!([{"regions":[],"outlives":[],"skip_binder":tagged(json!({
        "kind":{"TraitImpl":base_src["impl_ref"]},"trait_decl_ref":base_src["trait_ref"]
    }))}]);
    let metadata: l::ItemMeta =
        serde_json::from_value(mutable_impl["item_meta"].clone()).map_err(|_| INDEX)?;
    let [alloc, vec, l::PathPart::Other(impl_path)] = metadata.name.as_slice() else {
        return Err(INDEX.into());
    };
    require(
        !metadata.is_local
            && !metadata.is_extern
            && alloc.ident() == Some("alloc")
            && vec.ident() == Some("vec")
            && without_span(
                impl_path.clone(),
                "/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0",
            ) == expected_path
            && mutable_impl["src"] == "Normal"
            && mutable_impl["is_negative"] == false
            && mutable_impl["is_unsafe"] == false
            && mutable_impl["impl_trait"] == source_impl["trait_ref"]
            && mutable_impl["methods"] == json!([methods])
            && mutable_impl["types"] == json!([])
            && mutable_impl["consts"] == json!([])
            && mutable_impl["implied_trait_refs"] == expected_inherited
            && without_span(mutable_impl["generics"].clone(), "/trait_clauses/0")
                == without_span(base_trait_impl["generics"].clone(), "/trait_clauses/0"),
    )
}

pub(crate) fn check_trait(
    source: &l::Source,
    base_trait: l::Id,
    inherited_trait: l::Id,
) -> Result<()> {
    let original = trait_definition(source, base_trait)?;
    let mutable = trait_definition(source, inherited_trait)?;
    let [original_method] = array(original.details.get("methods").ok_or(INDEX)?)? else {
        return Err(INDEX.into());
    };
    let [method] = array(mutable.details.get("methods").ok_or(INDEX)?)? else {
        return Err(INDEX.into());
    };
    let mut generic = original.details.get("generics").ok_or(INDEX)?.clone();
    generic["types"][2]["name"] = json!("Self_Clause0_Output");
    let ty = |index| tagged(json!({"TypeVar":{"Free":index}}));
    let implied = mutable.details.get("implied_clauses").ok_or(INDEX)?.clone();
    let inherited = json!([{
        "clause_id":0,"origin":"WhereClauseOnTrait",
        "trait_":{"regions":[],"outlives":[],"skip_binder":{
            "id":base_trait,"generics":arguments(json!([ty(0),ty(1),ty(2)]))
        }}
    }]);
    require(
        !mutable.item_meta.is_local
            && !mutable.item_meta.is_extern
            && match mutable.item_meta.name.as_slice() {
                [a, b, c, d] => {
                    a.ident() == Some("core")
                        && b.ident() == Some("ops")
                        && c.ident() == Some("index")
                        && d.ident() == Some("IndexMut")
                }
                _ => false,
            }
            && mutable.details.get("src") == Some(&json!("Normal"))
            && mutable.details.get("is_unsafe") == Some(&json!(false))
            && mutable.details.get("is_auto") == Some(&json!(false))
            && mutable.details.get("generics") == Some(&generic)
            && mutable.details.get("types") == Some(&json!([]))
            && mutable.details.get("consts") == Some(&json!([]))
            && without_span(implied, "/0") == inherited
            && method["kind"] == json!({"TraitMethod":[inherited_trait,0]})
            && method["params"] == original_method["params"]
            && method["skip_binder"]["name"] == "index_mut"
            && method["skip_binder"].get("default") == Some(&Value::Null)
            && method["skip_binder"]["signature"]
                == mutable_signature(&original_method["skip_binder"]["signature"]),
    )?;

    Ok(())
}

fn parse_statement(row: Row<'_>) -> Result<l::Statement> {
    serde_json::from_value(row.1.clone()).map_err(|_| INDEX.into())
}
fn function(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    one(source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id))
}
fn trait_definition(source: &l::Source, id: l::Id) -> Result<&l::TraitDeclaration> {
    one(source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id))
}
fn trait_implementation(source: &l::Source, id: l::Id) -> Result<&Value> {
    one(source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|d| d["def_id"] == id))
}
fn one<T>(mut iter: impl Iterator<Item = T>) -> Result<T> {
    let first = iter.next().ok_or(INDEX)?;
    if iter.next().is_some() {
        return Err(INDEX.into());
    }
    Ok(first)
}
fn mutable_signature(base: &Value) -> Value {
    let mut signature = base.clone();
    signature["inputs"][0]["Untagged"]["Ref"][2] = json!("Mut");
    signature["output"]["Untagged"]["Ref"][2] = json!("Mut");
    signature
}
fn without_span(mut value: Value, pointer: &str) -> Value {
    if let Some(object) = value.pointer_mut(pointer).and_then(Value::as_object_mut) {
        object.remove("span");
    }
    value
}
fn tagged(value: Value) -> Value {
    json!({"Untagged":value})
}
fn arguments(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
