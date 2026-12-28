//! Source witnesses for allocation-only generated product drops.
use super::{RecordContext, Result, l, wire_views};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[cfg(test)]
mod app_fixture;
mod cleanup;
pub(crate) use cleanup::Cleanup;

#[derive(Default)]
pub(crate) struct Releases(BTreeMap<l::Id, Result<Release>>, Option<l::Id>);

struct Release {
    glue: l::Id,
    fields: Vec<l::Untagged<l::Type>>,
}

impl Releases {
    #[allow(dead_code)] // Only shared-unit discovery supplies host wire identities.
    pub(crate) fn identify(source: &l::Source, records: &RecordContext<'_>) -> Self {
        let candidates = source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|decl| {
                (decl.item_meta.is_local && decl.kind.get("Struct").is_some())
                    || records.wire_records.contains(&decl.def_id)
            })
            .map(|decl| decl.def_id)
            .collect();
        Self::identify_records(source, records, &candidates)
    }

    /// Check only the requested nominal source products. This witnesses the
    /// drop body independently of anyone's ownership, loans or wire scope.
    #[allow(dead_code)] // Shared-unit discovery supplies selected source nominals.
    pub(crate) fn identify_records(
        source: &l::Source,
        records: &RecordContext<'_>,
        candidates: &BTreeSet<l::Id>,
    ) -> Self {
        let check = Shapes { source, records };
        Self(
            candidates
                .iter()
                .map(|&id| {
                    let ty = json!({"Untagged":{"Adt":{"id":id,"builtin":null,
                "generics":arguments(json!([]),json!([]))}}});
                    let release = check
                        .product(id, &ty, &mut BTreeSet::new())
                        .and_then(|glue| {
                            let fields = check
                                .product_fields(id)?
                                .iter()
                                .map(|field| {
                                    serde_json::from_value(field["ty"].clone())
                                        .map_err(|_| "invalid wire release field type".into())
                                })
                                .collect::<Result<_>>()?;
                            Ok(Release {
                                glue: glue.def_id,
                                fields,
                            })
                        });
                    (id, release)
                })
                .collect(),
            records.owned_text.standard_destructor(source).ok(),
        )
    }

    /// Check a closed scalar element whose scope carries no executable
    /// destructor. A retained destructor requires its own source witness.
    pub(crate) fn require_trivial_element(
        source: &l::Source,
        records: &RecordContext<'_>,
        element: &l::Adt,
    ) -> Result<()> {
        if records.option_drops.has_product_metadata(element.id) {
            return Err("external removal refuses a retained element destructor".into());
        }
        Shapes { source, records }.trivial_scalar_product_without_glue(element)
    }

    /// A returned product may have no drop body when it is moved out
    /// directly. Check the retained implementations independently of the
    /// field layout. Never treat a String carrier as a trivial scalar.
    pub(crate) fn returned_text_field(
        source: &l::Source,
        records: &RecordContext<'_>,
        adt: &l::Adt,
    ) -> Result<()> {
        let check = Shapes { source, records };
        let bad = "returned text needs a closed single String field";
        if adt.builtin.is_some()
            || serde_json::to_value(&adt.generics).ok() != Some(arguments(json!([]), json!([])))
        {
            return Err(bad.into());
        }
        let [field] = check.product_fields(adt.id)? else {
            return Err(bad.into());
        };
        let ty: l::Untagged<l::Type> =
            serde_json::from_value(field["ty"].clone()).map_err(|_| bad)?;
        if !records.owned_text.is_string(ty.get()) {
            return Err(bad.into());
        }
        if records.option_drops.has_product_metadata(adt.id) {
            Self::check_closed_product(source, records, adt)
        } else {
            check.no_custom_drop(adt)
        }
    }

    pub(super) fn check_closed_product(
        source: &l::Source,
        records: &RecordContext<'_>,
        adt: &l::Adt,
    ) -> Result<()> {
        let check = Shapes { source, records };
        if records.option_drops.has_product_metadata(adt.id) {
            if adt.builtin.is_some()
                || serde_json::to_value(&adt.generics).ok() != Some(arguments(json!([]), json!([])))
            {
                return Err("record release requires the exact nominal product type".into());
            }
            let ty =
                json!({"Untagged":{"Adt":{"id":adt.id,"builtin":null,"generics":adt.generics}}});
            check.product(adt.id, &ty, &mut BTreeSet::new())?;
            Ok(())
        } else {
            check.trivial_scalar_product_without_glue(adt)
        }
    }

    pub(super) fn candidate(&self, id: l::Id) -> bool {
        self.0.contains_key(&id)
    }

    pub(super) fn field(&self, owner: l::Id, index: usize) -> Option<&l::Type> {
        self.0
            .get(&owner)?
            .as_ref()
            .ok()?
            .fields
            .get(index)
            .map(l::Untagged::get)
    }

    fn string_destructor(&self) -> Option<l::Id> {
        self.1
    }

    pub(crate) fn accepts(
        &self,
        adt: &l::Adt,
        pointer: &Value,
        kind: &Value,
        bound: u64,
    ) -> Result<bool> {
        let Some(glue) = self.0.get(&adt.id) else {
            return Ok(false);
        };
        if adt.builtin.is_some()
            || serde_json::to_value(&adt.generics).ok() != Some(arguments(json!([]), json!([])))
        {
            return Err("wire release requires the exact nominal product type".into());
        }
        let glue = glue.as_ref().map_err(String::clone)?.glue;
        check_pointer(pointer, kind, "Conditional", glue, json!([]), bound)?;
        Ok(true)
    }
}

fn arguments(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}

pub(crate) fn check_pointer(
    pointer: &Value,
    kind: &Value,
    expected_kind: &str,
    glue: l::Id,
    types: Value,
    bound: u64,
) -> Result<()> {
    let regions = &pointer["generics"]["regions"];
    if kind != expected_kind
        || !matches!(regions.as_array().map(Vec::as_slice), Some([region])
            if wire_views::body_region(region, bound))
        || *pointer != json!({"kind":{"Fun":glue},"generics":arguments(regions.clone(),types)})
    {
        return Err("wire release requires exact generated drop instantiation".into());
    }
    Ok(())
}

const SHAPE: &str = "unexpected generated wire drop body";

struct DropField<'a> {
    index: usize,
    raw: &'a Value,
    ty: l::Untagged<l::Type>,
}

struct ProductBody<'a> {
    owner_type: &'a Value,
    receiver: &'a Value,
    unit: &'a Value,
    bound: u64,
}

struct Shapes<'a, 'source> {
    source: &'source l::Source,
    records: &'a RecordContext<'source>,
}

impl<'source> Shapes<'_, 'source> {
    fn product(
        &self,
        id: l::Id,
        ty: &Value,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<&'source l::Declaration> {
        if visiting.len() == 32 || !visiting.insert(id) {
            return Err("wire release refuses recursive record drop shapes".into());
        }
        let result = self.check_product(id, ty, visiting);
        visiting.remove(&id);
        result
    }

    fn check_product(
        &self,
        id: l::Id,
        ty: &Value,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<&'source l::Declaration> {
        let fields = self.product_fields(id)?;
        let glue_id = self.records.option_drops.product(id)?;
        let glue = self.function(glue_id)?;
        let body = glue
            .body
            .as_object()
            .filter(|body| body.len() == 1)
            .and_then(|body| body.get("Structured"))
            .ok_or(SHAPE)?;
        let bound = body["bound_body_regions"]
            .as_u64()
            .ok_or("missing wire drop body regions")?;
        let unit = &glue.signature["output"];
        let mut owned = Vec::new();
        for (index, field) in fields.iter().enumerate() {
            let raw = &field["ty"];
            let ty: l::Untagged<l::Type> = serde_json::from_value(raw.clone())
                .map_err(|_| "invalid wire release field type")?;
            if !self.is_trivial(ty.get(), raw, unit)? {
                owned.push(DropField { index, raw, ty });
            }
        }
        let locals = &body["locals"];
        let Some([ret, arg]) = locals["locals"].as_array().map(Vec::as_slice) else {
            return Err("unexpected generated wire drop locals".into());
        };
        let receiver = &arg["ty"];
        if locals["arg_count"] != 1
            || ret["index"] != 0
            || ret["ty"] != *unit
            || arg["index"] != 1
            || !matches!(receiver.pointer("/Untagged/Ref").and_then(Value::as_array).map(Vec::as_slice),
                Some([region, actual, mode])
                if wire_views::body_region(region, bound) && actual == ty && mode == "Mut")
        {
            return Err("unexpected generated wire drop receiver".into());
        }
        let statements = statement_kinds(&body["body"])?;
        let [live, field_drops @ .., assign, dead, ret] = statements.as_slice() else {
            return Err(SHAPE.into());
        };
        if **live != json!({"StorageLive":0})
            || **dead != json!({"StorageDead":1})
            || **ret != "Return"
        {
            return Err(SHAPE.into());
        }
        if field_drops.len() != owned.len() || owned.len() > 2 {
            return Err(SHAPE.into());
        }
        if **assign
            != json!({"Assign":[{"kind":{"Local":0},"ty":unit},
            {"Aggregate":[{"Adt":[unit["Untagged"]["Adt"],null,null]},[]]}]})
        {
            return Err(SHAPE.into());
        }
        let product = ProductBody {
            owner_type: ty,
            receiver,
            unit,
            bound,
        };
        for (position, statement) in field_drops.iter().enumerate() {
            let cleanup = self.checked_field(statement, &owned[position], &product, visiting)?;
            self.remaining_fields(cleanup, &owned[position + 1..], &product, visiting)?;
        }
        Ok(glue)
    }

    fn product_fields(&self, id: l::Id) -> Result<&'source [Value]> {
        let mut declarations = self
            .source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == id);
        let decl = declarations
            .next()
            .ok_or("wire release requires a closed local product")?;
        if declarations.next().is_some()
            || !decl.item_meta.is_local
            || decl.item_meta.is_extern
            || decl.src != "Normal"
            || decl.ptr_metadata != "None"
            || !decl.generics.values().all(Vec::is_empty)
            || !decl.kind.as_object().is_some_and(|kind| kind.len() == 1)
        {
            return Err("wire release requires a closed local product".into());
        }
        decl.kind["Struct"]
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| "wire release requires a closed local product".into())
    }

    fn checked_field<'a>(
        &self,
        statement: &'a Value,
        field: &DropField<'_>,
        body: &ProductBody<'_>,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<&'a Value> {
        let drop = statement
            .as_object()
            .filter(|object| object.len() == 1)
            .and_then(|object| object.get("Drop"))
            .filter(|drop| drop.as_object().is_some_and(|fields| fields.len() == 4))
            .ok_or(SHAPE)?;
        let root = json!({"kind":{"Local":1},"ty":body.receiver});
        let base = json!({"kind":{"Projection":[root,"Deref"]},"ty":body.owner_type});
        if drop["place"]
            != json!({"kind":{"Projection":[base,{"Field":[null,field.index]}]},"ty":field.raw})
        {
            return Err(SHAPE.into());
        }
        self.field_drop(
            field.ty.get(),
            field.raw,
            drop,
            (body.unit, body.bound),
            visiting,
        )?;
        Ok(&drop["on_unwind"])
    }

    fn remaining_fields(
        &self,
        cleanup: &Value,
        remaining: &[DropField<'_>],
        body: &ProductBody<'_>,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        let statements = statement_kinds(cleanup)?;
        let [pending @ .., dead, resume] = statements.as_slice() else {
            return Err(SHAPE.into());
        };
        if **dead != json!({"StorageDead":1}) || **resume != "UnwindResume" {
            return Err(SHAPE.into());
        }
        match (pending, remaining) {
            ([], []) => Ok(()),
            ([statement], [field]) => {
                // One remaining field must be dropped in original order. Its
                // separate region is validated; a second failure terminates.
                let second = self.checked_field(statement, field, body, visiting)?;
                let panic = l::generated_destruct::panic_in_cleanup(self.source)?
                    .ok_or("missing wire release panic-in-cleanup provenance")?;
                let terminal = json!({"UnwindTerminate":["InCleanup",{"id":panic,
                    "generics":arguments(json!([]),json!([]))}]});
                if statement_kinds(second)? != [&json!({"StorageDead":1}), &terminal] {
                    return Err(
                        "wire release requires exact remaining-field cleanup termination".into(),
                    );
                }
                Ok(())
            }
            _ => Err("wire release requires exact remaining-field cleanup order".into()),
        }
    }

    fn field_drop(
        &self,
        ty: &l::Type,
        raw: &Value,
        drop: &Value,
        (unit, bound): (&Value, u64),
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        let pointer = &drop["fn_ptr"];
        let kind = &drop["kind"];
        if let Some(element) = self.records.vectors.element(ty)? {
            let raw_element = &raw["Untagged"]["Adt"]["generics"]["types"][0];
            if !self.is_trivial(element.get(), raw_element, unit)? {
                let l::Type::Adt(adt) = element.get() else {
                    return Err("wire release refuses the Vec element drop shape".into());
                };
                if self.records.option_drops.has_product_metadata(adt.id) {
                    self.product(adt.id, raw_element, visiting)?;
                } else {
                    self.trivial_scalar_product_without_glue(adt)?;
                }
            }
            let place = serde_json::from_value(drop["place"].clone())
                .map_err(|_| "invalid wire Vec drop place")?;
            if !self
                .records
                .vectors
                .validate_precise_drop(&place, pointer, kind)?
            {
                return Err("wire release requires standard Vec drop metadata".into());
            }
            let regions = &pointer["generics"]["regions"];
            let glue = pointer["kind"]["Fun"]
                .as_u64()
                .and_then(|id| l::Id::try_from(id).ok())
                .ok_or("missing wire Vec drop function")?;
            if !wire_views::body_region(&regions[0], bound) || self.function(glue)?.body != "Opaque"
            {
                return Err("wire release requires opaque standard Vec drop glue".into());
            }
            return Ok(());
        }
        let l::Type::Adt(adt) = ty else {
            return Err("wire release refuses the field drop shape".into());
        };
        let glue = if self.records.owned_text.is_string(ty) {
            self.records.owned_text.standard_destructor(self.source)?
        } else {
            self.product(adt.id, raw, visiting)?.def_id
        };
        check_pointer(pointer, kind, "Precise", glue, json!([]), bound)
    }

    fn is_trivial(&self, ty: &l::Type, raw: &Value, unit: &Value) -> Result<bool> {
        if let l::Type::Adt(adt) = ty
            && self.records.enums.is_candidate(adt)
        {
            return self.records.enums.checked_copy_layout(adt);
        }
        if let l::Type::Adt(adt) = ty
            && self.records.is_optional(adt)
        {
            return Ok(self.records.optional_payload(adt)?.is_some_and(|payload| {
                matches!(
                    super::ty(payload.get()),
                    Ok(core_ir::Type::UInt(core_ir::UInt::U32))
                )
            }));
        }
        if let l::Type::Adt(adt) = ty
            && !self.records.option_drops.has_product_metadata(adt.id)
            && self.trivial_scalar_product_without_glue(adt).is_ok()
        {
            return Ok(true);
        }
        Ok(raw == unit
            || matches!(
                super::ty(ty),
                Ok(core_ir::Type::Bool | core_ir::Type::UInt(_))
            ))
    }

    fn trivial_scalar_product_without_glue(&self, adt: &l::Adt) -> Result<()> {
        let refuse =
            || "wire release lacks a closed scalar element and no-custom-drop witness".to_owned();
        if adt.builtin.is_some()
            || serde_json::to_value(&adt.generics).ok() != Some(arguments(json!([]), json!([])))
        {
            return Err(refuse());
        }
        for field in self.product_fields(adt.id)? {
            let ty: l::Untagged<l::Type> =
                serde_json::from_value(field["ty"].clone()).map_err(|_| refuse())?;
            if !matches!(
                super::ty(ty.get()),
                Ok(core_ir::Type::UInt(core_ir::UInt::U32) | core_ir::Type::Bool)
            ) {
                return Err(refuse());
            }
        }
        self.no_custom_drop(adt)
    }

    fn no_custom_drop(&self, adt: &l::Adt) -> Result<()> {
        let refuse =
            || "wire release lacks a closed scalar element and no-custom-drop witness".to_owned();
        // Pinned Charon records all retained trait implementations and the
        // standard Drop declaration whenever a custom destructor is reachable.
        // This intentionally narrow no-glue case requires that declaration to
        // be absent and no implementation to name this exact nominal Self.
        if self.source.translated.trait_decls.iter().flatten().any(|decl|
            decl.item_meta.lang_item.as_deref()==Some("Drop")
                || matches!(decl.item_meta.name.as_slice(),[a,b,c,d]
                    if a.ident()==Some("core") && b.ident()==Some("ops") && c.ident()==Some("drop") && d.ident()==Some("Drop")))
        {
            return Err(refuse());
        }
        let entries = self
            .source
            .translated
            .trait_impls
            .as_ref()
            .ok_or_else(refuse)?;
        let trait_ids: BTreeSet<_> = self
            .source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .map(|decl| decl.def_id as u64)
            .collect();
        let mut implementations = BTreeSet::new();
        for entry in entries.iter().filter(|entry| !entry.is_null()) {
            if !matches!(entry["src"].as_str(), Some("Normal" | "Builtin"))
                || !entry["def_id"]
                    .as_u64()
                    .is_some_and(|id| implementations.insert(id))
                || !entry["impl_trait"]["id"]
                    .as_u64()
                    .is_some_and(|id| trait_ids.contains(&id))
            {
                return Err(refuse());
            }
            let source_self = entry
                .pointer("/impl_trait/generics/types/0")
                .ok_or_else(refuse)?;
            let source_self: l::Untagged<l::Type> =
                serde_json::from_value(source_self.clone()).map_err(|_| refuse())?;
            if matches!(source_self.get(), l::Type::Unsupported)
                || matches!(source_self.get(),l::Type::Adt(owned) if owned.id==adt.id)
            {
                return Err(refuse());
            }
        }
        Ok(())
    }

    fn function(&self, id: l::Id) -> Result<&'source l::Declaration> {
        self.source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == id)
            .ok_or_else(|| "missing checked wire drop function".into())
    }
}

fn statement_kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or("missing generated wire drop statements")?
        .iter()
        .map(|statement| {
            statement
                .get("kind")
                .ok_or_else(|| "missing wire drop statement kind".into())
        })
        .collect()
}
