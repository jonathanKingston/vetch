//! A readonly view of one authenticated private record String field.
//! Storage admission establishes the inherited capability and absence of
//! mutable aliases to this owner across both local and host calls.
use super::super::Result;
use super::{Analyzer, Plan, l, same_ref, scoped, shared_ref};
use crate::{
    llbc_storage_plan::{Access, FunctionPlan, RegionIdentity, Shape},
    scalar_core::{RecordContext, cleanup_free_call, host_calls, readonly_host_leaf, wire_views},
};
use serde_json::Value;
use std::{collections::BTreeSet, ptr};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct StableOwner {
    /// The original LLBC local of an inherited, stable readonly parameter.
    pub(crate) parameter: l::Id,
    pub(crate) record: l::Id,
    pub(crate) field: usize,
}

pub(crate) struct Contract<'source> {
    source: &'source l::Source,
    body: &'source Value,
    declaration: l::Id,
    pub(crate) owner: StableOwner,
    free_region: usize,
    independent_calls: BTreeSet<l::Id>,
    pub(crate) receiver: l::Id,
    pub(crate) carrier: l::Id,
    pub(crate) aliases: BTreeSet<l::Id>,
}

impl<'source> Contract<'source> {
    pub(crate) fn certify(
        source: &'source l::Source,
        declaration: &'source l::Declaration,
        records: &RecordContext<'source>,
        owner: StableOwner,
        independent_calls: BTreeSet<l::Id>,
    ) -> Result<Self> {
        let signature: l::Signature = serde_json::from_value(declaration.signature.clone())
            .map_err(|_| "private String field requires a decoded signature")?;
        if source.charon_version != "0.1.343"
            || source.translated.preset != "Aeneas"
            || source.has_errors
            || !ptr::eq(
                declaration,
                original_declaration(source, declaration.def_id)?,
            )
            || !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.item_meta.opacity != "Transparent"
            || declaration.src != "Normal"
            || signature.is_unsafe != false
            || signature.abi != "Rust"
            || signature.is_variadic
            || !matches!(records.ty(signature.output.get()), Ok(core_ir::Type::Unit))
        {
            return Err("private String field requires a transparent local Rust procedure".into());
        }
        let argument = owner
            .parameter
            .checked_sub(1)
            .and_then(|index| signature.inputs.get(index))
            .ok_or("private String field requires an inherited parameter")?;
        let (region, adt) = shared_ref(argument.get())
            .ok_or("private String field requires a readonly parameter")?;
        let free_region = region["Var"]["Free"]
            .as_u64()
            .filter(|index| *region == serde_json::json!({"Var":{"Free":index}}))
            .filter(|index| {
                declaration.generics.get("regions").is_some_and(|regions| {
                    regions
                        .get(*index as usize)
                        .is_some_and(|region| region["late_bound"] == true)
                })
            })
            .and_then(|index| usize::try_from(index).ok())
            .ok_or("private String field requires its original free region")?;
        let mut records_matching = source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|d| d.def_id == owner.record);
        let nominal = records_matching
            .next()
            .ok_or("private String field requires an original nominal record")?;
        let Some(field_ty) = nominal.kind["Struct"]
            .as_array()
            .and_then(|fields| fields.get(owner.field))
        else {
            return Err("private String field requires an original record field".into());
        };
        let field_ty: l::Untagged<l::Type> = serde_json::from_value(field_ty["ty"].clone())
            .map_err(|_| "private String field requires an exact declared field type")?;
        if owner.record != adt.id
            || !nominal.item_meta.is_local
            || nominal.item_meta.is_extern
            || nominal.src != "Normal"
            || nominal.ptr_metadata != "None"
            || records.wire_scope
            || records.adt(adt).is_err()
            || !records.owned_text.is_string(field_ty.get())
            || records_matching.next().is_some()
        {
            return Err("private String field requires its declared readonly record field".into());
        }
        for &target in &independent_calls {
            let candidate = original_declaration(source, target)?;
            let signature: l::Signature = serde_json::from_value(candidate.signature.clone())
                .map_err(|_| "private String scope requires checked independent call signature")?;
            if !candidate.item_meta.is_local
                || candidate.item_meta.is_extern
                || candidate.src != "Normal"
                || signature.is_unsafe != false
                || signature.is_variadic
                || signature.abi != "Rust"
                || target == declaration.def_id
            {
                return Err(
                    "private String scope requires a checked local independent call".into(),
                );
            }
        }
        let l::Body::Structured(typed) = serde_json::from_value(declaration.body.clone())
            .map_err(|_| "private String field requires a decoded original body")?
        else {
            return Err("private String field requires a structured original body".into());
        };
        if typed.locals.arg_count != signature.inputs.len() {
            return Err("private String field requires the original argument locals".into());
        }
        let mut result = Self {
            source,
            body: &declaration.body,
            declaration: declaration.def_id,
            owner,
            free_region,
            independent_calls,
            receiver: 0,
            carrier: 0,
            aliases: BTreeSet::new(),
        };
        let private_plan = Plan::build_for_readonly_field(
            &typed,
            result.body,
            records,
            &Default::default(),
            &result,
        )?
        .readonly_field
        .ok_or("private String field requires one original view")?;
        result.receiver = private_plan.receiver;
        result.carrier = private_plan.carrier;
        result.aliases = private_plan.aliases;
        Ok(result)
    }

    pub(crate) fn check_plan(&self, raw: &Value, plan: Option<&FunctionPlan>) -> Result<()> {
        let parameter = plan
            .filter(|plan| plan.declaration == self.declaration)
            .and_then(|plan| plan.parameters.get(self.owner.parameter - 1));
        if !ptr::eq(raw, self.body)
            || !matches!(parameter, Some(Shape::Reference {
            region: RegionIdentity::Free(region), record, access: Access::Shared,
        }) if *region == self.free_region && *record == self.owner.record)
        {
            return Err(
                "private String field requires its original checked readonly storage plan".into(),
            );
        }
        Ok(())
    }

    pub(super) fn matches_field(
        &self,
        place: &l::Place,
        body: &l::StructuredBody,
        bound: u64,
    ) -> bool {
        let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) = &place.kind else {
            return false;
        };
        let l::PlaceKind::Projection(reference, l::Projection::Deref) = &base.kind else {
            return false;
        };
        let l::PlaceKind::Local(owner) = reference.kind else {
            return false;
        };
        let l::Type::Adt(record) = base.ty.get() else {
            return false;
        };
        owner == self.owner.parameter
            && *field == self.owner.field
            && record.id == self.owner.record
            && shared_ref(reference.ty.get()).is_some_and(|(_, actual)| actual == record)
            && scoped(reference.ty.get(), bound)
            && body
                .locals
                .locals
                .iter()
                .any(|local| local.index == owner && same_ref(local.ty.get(), reference.ty.get()))
    }
}

fn original_declaration(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id);
    let candidate = declarations
        .next()
        .ok_or("private String field requires original declaration")?;
    if declarations.next().is_some() {
        return Err("private String field requires unique original declaration".into());
    }
    Ok(candidate)
}

#[derive(Default)]
pub(super) struct Sites {
    pub(super) receiver: l::Id,
    pub(super) carrier: l::Id,
    pub(super) aliases: BTreeSet<l::Id>,
}

impl Analyzer<'_, '_> {
    /// This scope has no owned destructors. The pinned extractor retires only
    /// the original parameters, in order, on these crossing calls.
    pub(super) fn readonly_field_unwind(&self, call: &l::CallStatement) -> Result<()> {
        cleanup_free_call(call)?;
        if !call.on_unwind.statements[..call.on_unwind.statements.len() - 1]
            .iter()
            .map(|stmt| match stmt.kind {
                l::StatementKind::StorageDead(id) => id,
                _ => unreachable!(),
            })
            .eq((1..=self.body.locals.arg_count).rev())
        {
            return Err("private String view unwind retires the wrong original parameters".into());
        }
        Ok(())
    }

    pub(super) fn readonly_field_call(
        &self,
        call: &l::CallStatement,
        view_arguments: &[usize],
    ) -> Result<()> {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(target) = reference.kind;
        let contract = self
            .readonly_field
            .ok_or("missing private String field contract")?;
        let declaration = original_declaration(contract.source, target)?;
        let formal_regions = declaration
            .generics
            .get("regions")
            .ok_or("private String view requires original readonly call binders")?;
        let Some(regions) = reference.generics.get("regions") else {
            return Err("private String view requires original readonly call regions".into());
        };
        let original_arity = declaration.signature["inputs"].as_array().map(Vec::len);
        if original_arity != Some(call.call.args.len())
            || regions.len() != formal_regions.len()
            || regions
                .iter()
                .filter_map(|region| region["Body"].as_u64())
                .collect::<BTreeSet<_>>()
                .len()
                != regions.len()
            || reference.generics.len() != 4
            || !["types", "const_generics", "trait_refs"]
                .iter()
                .all(|key| reference.generics.get(*key).is_some_and(Vec::is_empty))
            || regions
                .iter()
                .any(|value| !wire_views::body_region(value, self.bound))
            || call.call.safety != "Inherit"
        {
            return Err("private String view requires exact readonly call metadata".into());
        }
        self.readonly_field_unwind(call)?;
        if let Some(leaf) = self.records.readonly_host_leaves.get(&target) {
            let signature = self
                .records
                .host_signatures
                .get(&leaf.host)
                .ok_or("private String view requires the verified host capability")?;
            if leaf.arguments.len() != signature.parameters.len()
                || !matches!(
                    leaf.result,
                    readonly_host_leaf::Output::Unit
                        | readonly_host_leaf::Output::ScalarU32
                        | readonly_host_leaf::Output::Record(_)
                )
            {
                return Err("private String view requires a checked closed host leaf".into());
            }
            for &slot in view_arguments {
                if leaf.static_text_argument == Some(slot)
                    || !leaf
                        .arguments
                        .iter()
                        .zip(&signature.parameters)
                        .any(|(argument, ty)| {
                            *ty == core_ir::Type::Str
                                && *argument == readonly_host_leaf::Input::Argument(slot)
                        })
                {
                    return Err(
                        "private String view requires an authorized readonly text slot".into(),
                    );
                }
                host_calls::check_text_operand(&call.call.args[slot], self.bound)?;
            }
        } else if !view_arguments.is_empty()
            || !self
                .readonly_field
                .is_some_and(|plan| plan.independent_calls.contains(&target))
        {
            return Err("private String view crosses an unapproved call".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
