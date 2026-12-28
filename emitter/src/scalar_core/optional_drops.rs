//! Witness conditional cleanup of vacated slots and exact checked wire owners.
use super::{RecordContext, Result, l, local_place_occurrences, optional_records};
use crate::{
    llbc_storage_plan::{FunctionPlan, UnwindOwner},
    option_bindings::{NONE_TAG, SOME_TAG},
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(crate) struct Intrinsics {
    glue: Option<l::Id>,
    result_glue: Option<l::Id>,
    products: BTreeMap<l::Id, Result<l::Id>>,
    panic_in_cleanup: Option<l::Id>,
}

impl Intrinsics {
    #[allow(dead_code)] // Only shared-unit discovery populates source metadata.
    pub(crate) fn identify(source: &l::Source, option: Option<l::Id>) -> Result<Self> {
        let option_type = option.map(|option| {
            json!({"Untagged":{"Adt":{"id":option,"builtin":null,"generics":{
                "regions":[],"const_generics":[],"trait_refs":[],
                "types":[{"Untagged":{"TypeVar":{"Free":0}}}]
            }}}})
        });
        let result_type = l::result_schema::identify(source)?.map(|result| {
            json!({"Untagged":{"Adt":{"id":result.def_id,"builtin":null,"generics":{
                "regions":[],"const_generics":[],"trait_refs":[],
                "types":[{"Untagged":{"TypeVar":{"Free":0}}},{"Untagged":{"TypeVar":{"Free":1}}}]
            }}}})
        });
        let kind = source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.lang_item.as_deref() == Some("Destruct"))
            .map(|decl| decl.def_id);
        let locals: BTreeSet<_> = source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|decl| {
                decl.item_meta.is_local && decl.src == "Normal" && decl.kind.get("Struct").is_some()
            })
            .map(|decl| decl.def_id)
            .collect();
        let mut glue = None;
        let mut result_glue = None;
        let mut products = BTreeMap::new();
        for entry in source.translated.trait_impls.iter().flatten() {
            if entry["src"] != "Builtin" {
                continue;
            }
            let Some([self_type]) = entry["impl_trait"]["generics"]["types"]
                .as_array()
                .map(Vec::as_slice)
            else {
                continue;
            };
            if Some(self_type) == option_type.as_ref() {
                let id = l::generated_destruct::check(source, entry)?;
                if glue.replace(id).is_some() {
                    return Err("duplicate generated Option destructor".into());
                }
            } else if Some(self_type) == result_type.as_ref() {
                let id = l::generated_destruct::check(source, entry)?;
                if result_glue.replace(id).is_some() {
                    return Err("duplicate generated Result destructor".into());
                }
            } else if kind.is_some()
                && entry["impl_trait"]["id"]
                    .as_u64()
                    .and_then(|id| l::Id::try_from(id).ok())
                    == kind
                && let Some(id) = self_type
                    .pointer("/Untagged/Adt/id")
                    .and_then(Value::as_u64)
                    .and_then(|id| l::Id::try_from(id).ok())
                && locals.contains(&id)
            {
                let checked = l::generated_destruct::check(source, entry);
                if products.insert(id, checked).is_some() {
                    products.insert(id, Err("duplicate generated record destructor".into()));
                }
            }
        }
        let panic_in_cleanup = if option.is_some() || result_glue.is_some() || !products.is_empty()
        {
            l::generated_destruct::panic_in_cleanup(source)?
        } else {
            None
        };
        Ok(Self {
            glue,
            result_glue,
            products,
            panic_in_cleanup,
        })
    }

    /// Identity of the generated generic Result destructor only. The
    /// caller still has to validate its instantiated payloads and cleanup.
    pub(crate) fn result_destructor(&self) -> Result<l::Id> {
        self.result_glue
            .ok_or_else(|| "missing generated Result destructor".into())
    }

    #[allow(dead_code)] // Used by shared-unit drop discovery.
    pub(super) fn has_product_metadata(&self, id: l::Id) -> bool {
        self.products.contains_key(&id)
    }

    #[allow(dead_code)] // Used by shared-unit wire drop discovery.
    pub(super) fn product(&self, id: l::Id) -> Result<l::Id> {
        self.products
            .get(&id)
            .ok_or("missing generated record drop glue")?
            .clone()
    }

    pub(crate) fn check_drop(
        &self,
        function: &Value,
        kind: &Value,
        adt: &l::Adt,
        bound: u64,
    ) -> Result<()> {
        let product = self.products.get(&adt.id);
        let id = if let Some(product) = product {
            *product.as_ref().map_err(String::clone)?
        } else {
            self.glue.ok_or("missing generated Option destructor")?
        };
        let regions = &function["generics"]["regions"];
        let types = adt
            .generics
            .get("types")
            .ok_or("missing known empty Option payload type")?;
        if kind != "Conditional"
            || !matches!(regions.as_array().map(Vec::as_slice), Some([region])
                if region.as_object().is_some_and(|r| r.len() == 1)
                    && region["Body"].as_u64().is_some_and(|i| i < bound))
            || function
                != &json!({"kind":{"Fun":id}, "generics":{
                    "regions":regions, "types":types, "const_generics":[], "trait_refs":[]
                }})
        {
            return Err(if product.is_some() {
                "moved record requires exact conditional drop glue"
            } else {
                "known empty Option requires exact conditional drop glue"
            }
            .into());
        }
        Ok(())
    }

    pub(super) fn check_double_unwind(
        &self,
        cleanup: &Value,
        locals: &BTreeMap<l::Id, &l::Type>,
    ) -> Result<()> {
        let panic = self
            .panic_in_cleanup
            .ok_or("missing panic-in-cleanup provenance")?;
        check_cleanup_termination(cleanup, locals, panic)
    }
}

pub(super) fn check_cleanup_termination(
    cleanup: &Value,
    locals: &BTreeMap<l::Id, &l::Type>,
    panic: l::Id,
) -> Result<()> {
    let expected = json!({"UnwindTerminate":["InCleanup",{"id":panic,
        "generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}
    }]});
    let (last, prefix) = cleanup["statements"]
        .as_array()
        .and_then(|statements| statements.split_last())
        .ok_or("missing known empty Option cleanup termination")?;
    let mut dead = BTreeSet::new();
    if last["kind"] != expected
        || !prefix.iter().all(|statement| {
            let kind = &statement["kind"];
            kind.as_object().is_some_and(|kind| kind.len() == 1)
                && kind["StorageDead"]
                    .as_u64()
                    .and_then(|id| l::Id::try_from(id).ok())
                    .is_some_and(|id| locals.contains_key(&id) && dead.insert(id))
        })
    {
        return Err("known empty Option cleanup termination mismatch".into());
    }
    Ok(())
}

#[derive(Default)]
pub(crate) struct Plan {
    pub(crate) patterns: super::owned_text::prefix::Plan,
    pub(super) strings: super::owned_text::prefix::Owners,
    calls: BTreeSet<*const l::CallStatement>,
    drops: BTreeSet<*const l::Statement>,
    host_text_targets: BTreeMap<*const l::CallStatement, l::Id>,
    traversal_mention: Option<*const l::Statement>,
    traversal_clone: Option<*const l::CallStatement>,
    ignored_optional_payload: Option<*const l::Switch>,
}

type Empty<'a> = BTreeMap<l::Id, &'a l::Adt>;

#[derive(Clone, Copy)]
enum Cleanup {
    Reachable(Option<UnwindOwner>),
    AfterElidedDrop(l::Id),
    AfterVecNew,
    ResultOnly,
}

impl Plan {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        storage: Option<&FunctionPlan>,
    ) -> Result<Self> {
        let mut plan = Self {
            patterns: super::owned_text::prefix::Plan::build(body, raw, records)?,
            ..Self::default()
        };
        plan.strings =
            super::owned_text::prefix::Owners::build(body, raw, records, &plan.patterns)?;
        if records.option_declaration.is_some()
            || records.option_drops.result_glue.is_some()
            || !records.option_drops.products.is_empty()
        {
            let body_json = &raw["Structured"];
            let bound = body_json["bound_body_regions"].as_u64().unwrap_or(0);
            let mut witness = Witness::for_body(body, records, bound);
            witness.owned_reader = storage.is_some_and(|plan| plan.owned_reader);
            if records.checked_options {
                plan.check_text_observer(body, &witness)?;
                // The input check snapshots the text once. A body which
                // projects, moves, or returns that input needs live semantics.
                for param in body
                    .locals
                    .locals
                    .iter()
                    .filter(|p| (1..=body.locals.arg_count).contains(&p.index))
                {
                    if let l::Type::Adt(adt) = param.ty.get()
                        && records.general_option(adt)? == Some(super::c::OptionPayload::String)
                        && plan.ignored_optional_payload.is_none()
                    {
                        return Err(
                            "optional text inputs require a discriminant-only observer".into()
                        );
                    }
                }
            }
            plan.walk(
                &body.body,
                &body_json["body"],
                &witness,
                BTreeMap::new(),
                0,
                storage,
            )?;
        }
        let (calls, drops) =
            super::wire_drop::Cleanup::build(body, raw, records)?.into_quiet_sites();
        plan.calls.extend(calls);
        plan.drops.extend(drops);
        check_pattern_cleanup(&body.body, &plan)?;
        Ok(plan)
    }

    // A by-value Option<String> can be tested without extracting its field.
    // Bind the emitted Option<String> destructor and both branch bodies.
    // The normal drop is not evidence that this local is empty.
    fn check_text_observer(
        &mut self,
        body: &l::StructuredBody,
        witness: &Witness<'_, '_>,
    ) -> Result<()> {
        use l::StatementKind as S;
        let [start, branch, drop, end, ret] = body.body.statements.as_slice() else {
            return Ok(());
        };
        let (
            S::StorageLive(0),
            S::Switch(switch),
            S::Drop {
                place,
                fn_ptr,
                kind,
                on_unwind,
            },
            S::StorageDead(1),
            S::Return,
        ) = (&start.kind, &branch.kind, &drop.kind, &end.kind, &ret.kind)
        else {
            return Ok(());
        };
        let l::Scrutinee::Discriminant(subject) = &switch.data.scrutinee else {
            return Ok(());
        };
        let (l::Type::Adt(adt), l::Type::Adt(released)) = (subject.ty.get(), place.ty.get()) else {
            return Ok(());
        };
        if body.locals.arg_count != 1
            || body.locals.locals.len() != 2
            || !matches!(subject.kind, l::PlaceKind::Local(1))
            || !matches!(place.kind, l::PlaceKind::Local(1))
            || adt != released
            || !witness.local_type(1, adt)
            || witness.records.general_option(adt)? != Some(super::c::OptionPayload::String)
        {
            return Ok(());
        }
        optional_records::optional_arms(switch, adt)?;
        for arm in &switch.branches {
            let [statement] = arm.statements.as_slice() else {
                return Ok(());
            };
            let S::Assign(dest, l::Rvalue::Use(l::Operand::Const(value), mode)) = &statement.kind
            else {
                return Ok(());
            };
            if !matches!(dest.kind, l::PlaceKind::Local(0))
                || !matches!(value.get().kind, l::ConstantKind::Bool(_))
                || mode != "Yes"
            {
                return Ok(());
            }
        }
        let source = witness
            .records
            .pattern_source
            .ok_or("missing text source")?;
        // Charon emits the generic Option drop here and no direct String
        // call. Only the canonical opaque alloc String has the assumed
        // effect-free release. Never infer this for a user-defined payload.
        let payload = witness
            .records
            .optional_payload(adt)?
            .ok_or("missing text payload")?;
        let l::Type::Adt(inner) = payload.get() else {
            return Err("invalid String type".into());
        };
        let ty = source
            .translated
            .type_decls
            .get(inner.id)
            .and_then(Option::as_ref)
            .ok_or("missing String declaration")?;
        if ty.def_id != inner.id
            || ty.src != "Normal"
            || ty.kind != "Opaque"
            || !ty
                .item_meta
                .name
                .iter()
                .all(|p| matches!(p,l::PathPart::Ident {ident:(_,n)} if n == 0))
            || !witness.records.owned_text.is_string(payload.get())
        {
            return Err("unexpected optional String declaration".into());
        }
        witness
            .records
            .option_drops
            .check_drop(fn_ptr, kind, adt, witness.bound)?;
        let cleanup: l::Block =
            serde_json::from_value(on_unwind.clone()).map_err(|_| "malformed text drop unwind")?;
        if !matches!(
            cleanup.statements.as_slice(),
            [
                l::Statement {
                    kind: S::StorageDead(1)
                },
                l::Statement {
                    kind: S::UnwindResume
                }
            ]
        ) {
            return Err("unexpected text observer cleanup".into());
        }
        self.bind_ignored_optional_payload(switch);
        self.drops.insert(ptr::from_ref(drop));
        Ok(())
    }

    pub(super) fn bind_ignored_optional_payload(&mut self, switch: &l::Switch) {
        self.ignored_optional_payload = Some(ptr::from_ref(switch));
    }

    pub(super) fn ignores_optional_payload(&self, switch: &l::Switch) -> bool {
        self.ignored_optional_payload == Some(ptr::from_ref(switch))
    }

    pub(crate) fn bind_fresh_record(&mut self, source: &super::fresh_host_records::Bound<'_>) {
        let (calls, drops) = source.cleanup_sites();
        self.calls.extend(calls);
        self.drops.extend(drops);
    }

    pub(crate) fn bounded_traversal(
        bound: &super::vectors::bounded_map::observations::Bound<'_>,
    ) -> Self {
        let mut plan = Self::default();
        plan.bind_private_observations(bound);
        plan
    }

    pub(crate) fn bind_private_observations(
        &mut self,
        bound: &super::vectors::bounded_map::observations::Bound<'_>,
    ) {
        self.calls
            .extend(bound.quiet_calls.iter().map(|&call| ptr::from_ref(call)));
        self.drops.extend(
            bound
                .vacated_drops
                .iter()
                .map(|&statement| ptr::from_ref(statement)),
        );
        if let Some(sites) = &bound.conditional {
            self.traversal_mention = Some(ptr::from_ref(sites.mention));
            self.traversal_clone = Some(ptr::from_ref(sites.clone_call));
        }
    }

    pub(super) fn traversal_mention(&self, statement: &l::Statement) -> bool {
        self.traversal_mention == Some(ptr::from_ref(statement))
    }

    pub(crate) fn traversal_clone(&self, call: &l::CallStatement) -> bool {
        self.traversal_clone == Some(ptr::from_ref(call))
    }

    pub(crate) fn bind_host_text(
        &mut self,
        mut proof: super::owned_text::host_window::Plan,
    ) -> super::owned_text::view::Plan {
        self.drops.insert(proof.normal_drop);
        self.calls.append(&mut proof.call_unwinds);
        self.host_text_targets.append(&mut proof.host_targets);
        proof.into_text_views()
    }

    pub(crate) fn host_text_target(&self, call: &l::CallStatement) -> Option<l::Id> {
        self.host_text_targets.get(&ptr::from_ref(call)).copied()
    }

    pub(crate) fn strip_receivers(&self) -> &BTreeSet<l::Id> {
        self.strings.strip_receivers()
    }
    pub(crate) fn byte_view(&self, call: &l::CallStatement) -> bool {
        self.strings.byte_view == Some(ptr::from_ref(call))
    }
    pub(crate) fn bind_returned(&mut self, appends: &super::vector_appends::Sites<'_>) {
        self.calls.extend(appends.returned_cleanup.iter().copied());
        self.drops.extend(appends.vacated.iter().copied());
    }

    pub(crate) fn call_has_elidable_cleanup(&self, call: &l::CallStatement) -> bool {
        self.strings.call(call) || self.calls.contains(&ptr::from_ref(call))
    }

    pub(crate) fn is_elidable_drop(&self, statement: &l::Statement) -> bool {
        self.strings.drop_site(statement) || self.drops.contains(&ptr::from_ref(statement))
    }

    fn walk<'a>(
        &mut self,
        block: &'a l::Block,
        raw: &Value,
        witness: &Witness<'_, '_>,
        mut empty: Empty<'a>,
        skip: usize,
        storage: Option<&FunctionPlan>,
    ) -> Result<Empty<'a>> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original Option block")?;
        if originals.len() != block.statements.len() {
            return Err("original Option statement inventory mismatch".into());
        }
        for (position, (statement, original)) in block
            .statements
            .iter()
            .zip(originals)
            .enumerate()
            .skip(skip)
        {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    empty.remove(id);
                    continue;
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => continue,
                l::StatementKind::Switch(switch) => {
                    let raw_switch = &original["kind"]["Switch"];
                    let mut matched = None;
                    if let l::Scrutinee::Discriminant(place) = &switch.data.scrutinee
                        && let l::PlaceKind::Local(id) = place.kind
                        && let l::Type::Adt(adt) = place.ty.get()
                        && witness.records.is_optional(adt)
                        && witness.local_type(id, adt)
                    {
                        witness.records.optional_payload(adt)?;
                        let (none, some) = witness.records.option_arms(switch, adt)?;
                        matched = Some((none, some, id, adt));
                        empty.remove(&id);
                    }
                    let mut join = matched.is_some();
                    let mut preserved = empty.clone();
                    for (arm, branch) in switch.branches.iter().enumerate() {
                        let mut input = empty.clone();
                        let mut skip = 0;
                        if let Some((none, some, local, adt)) = matched {
                            if arm == none {
                                input.insert(local, adt);
                            } else if arm == some && witness.consumes_some(branch, local, adt)? {
                                input.insert(local, adt);
                                skip = 2;
                            }
                        }
                        let after = self.walk(
                            branch,
                            &raw_switch["branches"][arm],
                            witness,
                            input,
                            skip,
                            None,
                        )?;
                        preserved.retain(|id, ty| after.get(id) == Some(ty));
                        if let Some((_, _, local, adt)) = matched {
                            join &= after.get(&local).is_some_and(|value| *value == adt);
                        }
                    }
                    empty.clear();
                    if witness.owned_reader && !switch.branches.is_empty() {
                        empty = preserved;
                    }
                    if join && let Some((_, _, local, adt)) = matched {
                        empty.insert(local, adt);
                    }
                    continue;
                }
                l::StatementKind::Loop(_) => {
                    empty.clear();
                    continue;
                }
                l::StatementKind::Call(call) => {
                    let call_json = &original["kind"]["Call"]["call"];
                    empty.retain(|&id, _| local_place_occurrences(call_json, id) == 0);
                    let owner = storage
                        .and_then(|plan| plan.unwind_owners.get(&position))
                        .copied();
                    if witness.check_call_cleanup(call, &empty, owner)? {
                        self.calls.insert(ptr::from_ref(call));
                    }
                    empty.retain(|&id, _| {
                        local_place_occurrences(&original["kind"]["Call"]["dest"], id) == 0
                    });
                    continue;
                }
                l::StatementKind::Drop {
                    place,
                    fn_ptr,
                    kind,
                    on_unwind,
                } => {
                    if (self.patterns.has_fields() || self.strings.byte_view.is_some())
                        && self.strings.drop_site(statement)
                    {
                        // This product stack includes live, partially moved records.
                        // It was checked in full, including every exceptional edge.
                        if let l::PlaceKind::Local(id) = place.kind {
                            empty.remove(&id);
                        }
                        continue;
                    }
                    let mut local = witness.check_local_drop(place, fn_ptr, kind, &empty)?;
                    if local.is_none() {
                        let owner = storage
                            .and_then(|plan| plan.drop_owners.get(&position))
                            .copied();
                        local = witness.check_owner_release(place, fn_ptr, kind, owner)?;
                    }
                    if let Some(id) = local {
                        let cleanup: l::Block = serde_json::from_value(on_unwind.clone())
                            .map_err(|_| "invalid elided drop unwind")?;
                        empty.remove(&id);
                        if !witness.storage_and_resume(&cleanup)
                            && !witness.check_cleanup(
                                &cleanup,
                                &empty,
                                Cleanup::AfterElidedDrop(id),
                            )?
                        {
                            return Err(
                                "known empty Option requires storage cleanup and resume".into()
                            );
                        }
                        self.drops.insert(ptr::from_ref(statement));
                        continue;
                    }
                    // The original unwind cannot reach the next source statement.
                    // Only this dropped place can retire a vacated local on the normal edge.
                    empty.retain(|&id, _| {
                        local_place_occurrences(&original["kind"]["Drop"]["place"], id) == 0
                    });
                    continue;
                }
                _ => {}
            }
            let moved = if let l::StatementKind::Assign(destination, value) = &statement.kind {
                let retired_owner = storage
                    .and_then(|plan| plan.owned_return)
                    .filter(|exit| exit.statement == position)
                    .map(|exit| exit.owner);
                witness.product_move(destination, value, original, retired_owner)?
            } else {
                None
            };
            if moved.is_some_and(|(id, _)| empty.contains_key(&id)) {
                return Err("record move requires an initialized source".into());
            }
            empty.retain(|&id, _| local_place_occurrences(original, id) == 0);
            if let l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(NONE_TAG), None), operands),
            ) = &statement.kind
                && operands.is_empty()
                && witness.records.is_optional(adt)
                && let l::PlaceKind::Local(id) = dest.kind
                && matches!(dest.ty.get(), l::Type::Adt(actual) if actual == adt)
                && witness.local_type(id, adt)
            {
                witness.records.optional_payload(adt)?;
                empty.insert(id, adt);
            }
            if let Some((id, adt)) = moved {
                empty.insert(id, adt);
            }
        }
        Ok(empty)
    }
}

// A caller can use this only after checking the exact conditional drop and
// witnessing that its vector owner was vacated on the normal path.
pub(super) fn check_moved_vector_unwind(
    body: &l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
    owner: l::Id,
    cleanup: &Value,
) -> Result<()> {
    let block: l::Block = serde_json::from_value(cleanup.clone())
        .map_err(|_| "conditional Vec drop requires an exact unwind resume")?;
    let witness = Witness {
        owned_reader: false,
        records,
        bound: raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0),
        locals: body
            .locals
            .locals
            .iter()
            .map(|local| (local.index, local.ty.get()))
            .collect(),
        borrowed: BTreeSet::new(),
    };
    if witness.storage_and_resume(&block)
        || witness.check_cleanup(&block, &BTreeMap::new(), Cleanup::AfterElidedDrop(owner))?
    {
        return Ok(());
    }
    Err("conditional Vec drop requires an exact unwind resume".into())
}

pub(super) fn borrowed_locals(block: &l::Block) -> BTreeSet<l::Id> {
    fn collect(block: &l::Block, found: &mut BTreeSet<l::Id>) {
        for statement in &block.statements {
            match &statement.kind {
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) => {
                    let mut place = &borrow.place;
                    while let l::PlaceKind::Projection(parent, _) = &place.kind {
                        place = parent;
                    }
                    if let l::PlaceKind::Local(id) = place.kind {
                        found.insert(id);
                    }
                }
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        collect(branch, found);
                    }
                }
                l::StatementKind::Loop(body) => collect(body, found),
                _ => {}
            }
        }
    }
    let mut found = BTreeSet::new();
    collect(block, &mut found);
    found
}

struct Witness<'a, 'source> {
    records: &'a RecordContext<'source>,
    bound: u64,
    locals: BTreeMap<l::Id, &'a l::Type>,
    borrowed: BTreeSet<l::Id>,
    owned_reader: bool,
}

/// A normal Result release with an unwind tail checked by its caller.
pub(super) fn check_result_release(
    body: &l::StructuredBody,
    records: &RecordContext<'_>,
    bound: u64,
    raw: &Value,
) -> Result<()> {
    let l::StatementKind::Drop {
        place,
        fn_ptr,
        kind,
        ..
    } = serde_json::from_value(raw.clone()).map_err(|_| "invalid Result release")?
    else {
        return Err("expected Result release".into());
    };
    if !matches!(place.ty.get(), l::Type::Adt(adt) if records.is_result(adt))
        || Witness::for_body(body, records, bound)
            .check_local_drop(&place, &fn_ptr, &kind, &BTreeMap::new())?
            .is_none()
    {
        return Err("expected the original conditional Result release".into());
    }
    Ok(())
}

/// Validate a single result slot before a separately witnessed owned
/// product release. The caller checks the complete cleanup sequence.
pub(super) fn check_result_cleanup_slot(
    body: &l::StructuredBody,
    records: &RecordContext<'_>,
    bound: u64,
    raw: &Value,
) -> Result<bool> {
    let l::StatementKind::Drop {
        place,
        fn_ptr,
        kind,
        on_unwind,
    } = serde_json::from_value(raw.clone()).map_err(|_| "invalid Result cleanup slot")?
    else {
        return Ok(false);
    };
    if !matches!(place.ty.get(),l::Type::Adt(adt) if records.is_result(adt)) {
        return Ok(false);
    }
    let witness = Witness::for_body(body, records, bound);
    records
        .option_drops
        .check_double_unwind(&on_unwind, &witness.locals)?;
    Ok(witness
        .check_local_drop(&place, &fn_ptr, &kind, &BTreeMap::new())?
        .is_some())
}

pub(super) fn check_result_only_unwind(
    body: &l::StructuredBody,
    records: &RecordContext<'_>,
    bound: u64,
    cleanup: &Value,
) -> Result<bool> {
    if records.result_drop_source.is_none() {
        return Ok(false);
    }
    let cleanup: l::Block =
        serde_json::from_value(cleanup.clone()).map_err(|_| "invalid conditional Result unwind")?;
    Witness::for_body(body, records, bound).check_cleanup(
        &cleanup,
        &BTreeMap::new(),
        Cleanup::ResultOnly,
    )
}

impl<'scope, 'source> Witness<'scope, 'source> {
    fn for_body(
        body: &'scope l::StructuredBody,
        records: &'scope RecordContext<'source>,
        bound: u64,
    ) -> Self {
        Self {
            records,
            bound,
            locals: body
                .locals
                .locals
                .iter()
                .map(|local| (local.index, local.ty.get()))
                .collect(),
            borrowed: borrowed_locals(&body.body),
            owned_reader: false,
        }
    }

    fn local_type(&self, id: l::Id, expected: &l::Adt) -> bool {
        matches!(self.locals.get(&id), Some(l::Type::Adt(adt)) if adt == expected)
    }

    fn consumes_some(&self, block: &l::Block, local: l::Id, option: &l::Adt) -> Result<bool> {
        let Ok(binding) = optional_records::some_binding(block, local, option) else {
            return Ok(false);
        };
        let payload = self
            .records
            .optional_payload(option)?
            .ok_or("missing Option payload")?;
        let l::Type::Adt(expected) = payload.get() else {
            return Ok(false);
        };
        Ok(self.local_type(binding.destination, expected)
            && matches!(binding.target.ty.get(), l::Type::Adt(adt) if adt == expected)
            && matches!(binding.payload.ty.get(), l::Type::Adt(adt) if adt == expected))
    }

    fn product_move<'a>(
        &self,
        destination: &l::Place,
        value: &'a l::Rvalue,
        original: &Value,
        retired_owner: Option<l::Id>,
    ) -> Result<Option<(l::Id, &'a l::Adt)>> {
        let (l::PlaceKind::Local(dest), l::Type::Adt(written)) =
            (&destination.kind, destination.ty.get())
        else {
            return Ok(None);
        };
        if !self.local_type(*dest, written) {
            return Ok(None);
        }
        let operands = match value {
            l::Rvalue::Use(operand @ l::Operand::Move(_), mode) if mode == "Yes" => {
                return Ok(self.moved_product(
                    *dest,
                    operand,
                    Some(written),
                    original,
                    retired_owner,
                    false,
                ));
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(option, Some(SOME_TAG), None), fields)
                if self.records.is_optional(option)
                    && option == written
                    && let [operand] = fields.as_slice() =>
            {
                let payload = self.records.optional_payload(option)?;
                let Some(l::Type::Adt(expected)) = payload.as_ref().map(l::Untagged::get) else {
                    return Ok(None);
                };
                return Ok(self.moved_product(
                    *dest,
                    operand,
                    Some(expected),
                    original,
                    None,
                    *dest == 0,
                ));
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(result, Some(tag), None), fields)
                if self.records.is_result(result)
                    && result == written
                    && let [operand] = fields.as_slice() =>
            {
                super::result_value::arm(*tag)?;
                let payloads = self
                    .records
                    .result_payloads(result)?
                    .ok_or("missing Result payloads")?;
                let l::Type::Adt(expected) = payloads[*tag].get() else {
                    return Ok(None);
                };
                return Ok(self.moved_product(
                    *dest,
                    operand,
                    Some(expected),
                    original,
                    None,
                    false,
                ));
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(record, None, None), fields)
                if record == written && record.builtin.is_none() =>
            {
                fields
            }
            _ => return Ok(None),
        };
        // The actual lowering checks all aggregate field types before emission.
        // A unique Move of this whole local vacates it only on the normal edge.
        let mut moves = operands
            .iter()
            .filter_map(|operand| self.moved_product(*dest, operand, None, original, None, false));
        let first = moves.next();
        Ok(first.filter(|_| moves.next().is_none()))
    }

    fn moved_product<'a>(
        &self,
        dest: l::Id,
        operand: &'a l::Operand,
        expected: Option<&l::Adt>,
        original: &Value,
        retired_owner: Option<l::Id>,
        nested_return: bool,
    ) -> Option<(l::Id, &'a l::Adt)> {
        let l::Operand::Move(source) = operand else {
            return None;
        };
        let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&source.kind, source.ty.get()) else {
            return None;
        };
        (*id != dest
            && (!self.borrowed.contains(id) || retired_owner == Some(*id))
            && (self.records.option_drops.products.contains_key(&adt.id)
                || (self.owned_reader || (nested_return && self.records.checked_options))
                    && self.records.is_optional(adt)
                    && self
                        .records
                        .optional_payload(adt)
                        .ok()
                        .flatten()
                        .is_some_and(|inner| self.records.owned_text.is_string(inner.get())))
            && expected.is_none_or(|ty| ty == adt)
            && self.local_type(*id, adt)
            && local_place_occurrences(original, *id) == 1)
            .then_some((*id, adt))
    }

    fn empty_place<'a>(&self, place: &l::Place, empty: &Empty<'a>) -> Option<(l::Id, &'a l::Adt)> {
        let l::PlaceKind::Local(id) = place.kind else {
            return None;
        };
        let expected = *empty.get(&id)?;
        matches!(place.ty.get(), l::Type::Adt(adt) if adt == expected).then_some((id, expected))
    }

    fn check_local_drop(
        &self,
        place: &l::Place,
        glue: &Value,
        kind: &Value,
        empty: &Empty<'_>,
    ) -> Result<Option<l::Id>> {
        if let Some((id, adt)) = self.empty_place(place, empty) {
            self.records
                .option_drops
                .check_drop(glue, kind, adt, self.bound)?;
            return Ok(Some(id));
        }
        if let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&place.kind, place.ty.get())
            && self.records.is_result(adt)
            && self.local_type(*id, adt)
        {
            if self.borrowed.contains(id) {
                return Err("Result cleanup requires an unborrowed local".into());
            }
            self.check_result_drop(adt, glue, kind)?;
            return Ok(Some(*id));
        }
        if let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&place.kind, place.ty.get())
            && self.owned_reader
            && *id != 0
            && self.local_type(*id, adt)
            && let Some(source) = self.records.result_drop_source
        {
            let destructor = if self.records.owned_text.is_string(place.ty.get()) {
                Some(self.records.owned_text.standard_destructor(source)?)
            } else if self.records.option_drops.has_product_metadata(adt.id) {
                super::wire_drop::Releases::check_closed_product(source, self.records, adt)?;
                Some(self.records.option_drops.product(adt.id)?)
            } else {
                None
            };
            if let Some(destructor) = destructor {
                super::wire_drop::check_pointer(
                    glue,
                    kind,
                    "Conditional",
                    destructor,
                    json!([]),
                    self.bound,
                )?;
                return Ok(Some(*id));
            }
        }
        if let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&place.kind, place.ty.get())
            && self.records.is_wire(place.ty.get())
            && self.local_type(*id, adt)
            && self
                .records
                .wire_releases
                .accepts(adt, glue, kind, self.bound)?
        {
            return Ok(Some(*id));
        }
        Ok(None)
    }

    fn check_result_drop(&self, result: &l::Adt, pointer: &Value, kind: &Value) -> Result<()> {
        let source = self
            .records
            .result_drop_source
            .ok_or("unwitnessed Result source")?;
        let glue = self.records.option_drops.result_destructor()?;
        let payloads = self
            .records
            .result_payloads(result)?
            .ok_or("missing Result payloads")?;
        for payload in &payloads {
            let ty = payload.get();
            let option = match ty {
                l::Type::Adt(adt) if self.records.is_optional(adt) => {
                    self.records.optional_payload(adt)?
                }
                _ => None,
            };
            let leaf = option.as_ref().map_or(ty, l::Untagged::get);
            if matches!(
                super::ty(leaf),
                Ok(core_ir::Type::Unit | core_ir::Type::Bool | core_ir::Type::UInt(_))
            ) {
                continue;
            }
            if self.records.owned_text.is_string(leaf) {
                self.records.owned_text.standard_destructor(source)?;
            } else if let l::Type::Adt(product) = leaf {
                super::wire_drop::Releases::check_closed_product(source, self.records, product)?;
            } else {
                return Err("Result drop requires allocation-only payloads".into());
            }
        }
        super::wire_drop::check_pointer(
            pointer,
            kind,
            "Conditional",
            glue,
            json!(result.generics["types"]),
            self.bound,
        )
    }

    fn check_owner_release(
        &self,
        place: &l::Place,
        glue: &Value,
        kind: &Value,
        owner: Option<UnwindOwner>,
    ) -> Result<Option<l::Id>> {
        if let Some(owner) = owner
            && matches!(place.kind, l::PlaceKind::Local(id) if id == owner.local)
            && let l::Type::Adt(adt) = place.ty.get()
            && adt.id == owner.record
            && self.local_type(owner.local, adt)
            && self
                .records
                .storage_releases
                .accepts(adt, glue, kind, self.bound)?
        {
            Ok(Some(owner.local))
        } else {
            Ok(None)
        }
    }

    fn storage_and_resume(&self, block: &l::Block) -> bool {
        block.statements.split_last().is_some_and(|(last, prefix)| {
            matches!(last.kind, l::StatementKind::UnwindResume) && prefix.iter().all(|s| {
                matches!(s.kind, l::StatementKind::StorageDead(id) if self.locals.contains_key(&id))
            })
        })
    }

    fn check_call_cleanup(
        &self,
        call: &l::CallStatement,
        empty: &Empty<'_>,
        owner: Option<UnwindOwner>,
    ) -> Result<bool> {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        if self.records.host_regions.contains_key(&id) {
            return Ok(false);
        }
        // Standard Vec::new creates an empty vector with no allocation or
        // element operation. This is not the rule for other foreign calls.
        let edge = if self.records.vectors.matches_new_call(call)? {
            Cleanup::AfterVecNew
        } else {
            Cleanup::Reachable(owner)
        };
        self.check_cleanup(&call.on_unwind, empty, edge)
    }

    fn check_cleanup(&self, block: &l::Block, empty: &Empty<'_>, edge: Cleanup) -> Result<bool> {
        let Some((last, prefix)) = block.statements.split_last() else {
            return Ok(false);
        };
        if !matches!(last.kind, l::StatementKind::UnwindResume) {
            return Ok(false);
        }
        let retired = match edge {
            Cleanup::AfterElidedDrop(id) => Some(id),
            Cleanup::AfterVecNew | Cleanup::Reachable(_) | Cleanup::ResultOnly => None,
        };
        let unreachable_inventory = match edge {
            Cleanup::AfterElidedDrop(_) => true,
            Cleanup::AfterVecNew => true,
            Cleanup::Reachable(_) | Cleanup::ResultOnly => false,
        };
        let mut dropped = BTreeSet::new();
        let mut dead = BTreeSet::new();
        for statement in prefix {
            match &statement.kind {
                l::StatementKind::StorageDead(id)
                    if self.locals.contains_key(id) && dead.insert(*id) => {}
                l::StatementKind::Drop {
                    place,
                    fn_ptr,
                    kind,
                    on_unwind,
                } => {
                    // On a proved nonthrowing edge, validate generated cleanup
                    // metadata independently of the outer path's move facts. A
                    // reachable call unwind still needs its own vacancy or wire facts.
                    if matches!(edge, Cleanup::ResultOnly)
                        && !matches!(place.ty.get(), l::Type::Adt(adt) if self.records.is_result(adt))
                    {
                        return Ok(false);
                    }
                    let mut local = self.check_local_drop(place, fn_ptr, kind, empty)?;
                    if local.is_none()
                        && let Cleanup::Reachable(owner) = edge
                    {
                        local = self.check_owner_release(place, fn_ptr, kind, owner)?;
                    }
                    let inventory_only = if local.is_none()
                        && unreachable_inventory
                        && let (l::PlaceKind::Local(id), l::Type::Adt(adt)) =
                            (&place.kind, place.ty.get())
                        && self.local_type(*id, adt)
                    {
                        if self.records.option_drops.products.contains_key(&adt.id) {
                            self.records
                                .option_drops
                                .check_drop(fn_ptr, kind, adt, self.bound)?;
                            Some(*id)
                        } else if self
                            .records
                            .vectors
                            .validate_drop_metadata(place, fn_ptr, kind)?
                        {
                            let region = &fn_ptr["generics"]["regions"][0];
                            if !super::wire_views::body_region(region, self.bound) {
                                return Err("conditional Vec drop region is out of scope".into());
                            }
                            Some(*id)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let Some(id) = local.or(inventory_only) else {
                        return Ok(false);
                    };
                    if Some(id) == retired || dead.contains(&id) || !dropped.insert(id) {
                        return Err(
                            "known empty Option cleanup repeats or follows storage death".into(),
                        );
                    }
                    self.records
                        .option_drops
                        .check_double_unwind(on_unwind, &self.locals)?;
                }
                _ => return Ok(false),
            }
        }
        Ok(!dropped.is_empty())
    }
}

fn check_pattern_cleanup(block: &l::Block, plan: &Plan) -> Result<()> {
    for statement in &block.statements {
        match &statement.kind {
            l::StatementKind::Call(call)
                if plan.patterns.method(call).is_some()
                    && !plan.call_has_elidable_cleanup(call) =>
            {
                super::cleanup_free_call(call)?
            }
            l::StatementKind::Switch(s) => {
                for branch in &s.branches {
                    check_pattern_cleanup(branch, plan)?
                }
            }
            l::StatementKind::Loop(b) => check_pattern_cleanup(b, plan)?,
            _ => {}
        }
    }
    Ok(())
}
