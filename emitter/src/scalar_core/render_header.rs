//! Source-only witness for an ordered renderer prefix over a checked View.
#![allow(dead_code)] // Enrolled separately by the external continuation.

use super::{
    RecordContext, Result,
    fieldless_enums::Enums,
    l, promoted_str,
    readonly_host_leaf::{self, Input, Output},
    vectors::bounded_map::live_view::LiveView,
    wire_drop::Releases,
};
use frame::*;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) mod checked;
mod filter;
mod frame;
mod lookup;
pub(crate) mod row;
pub(crate) mod tail;

const SHAPE: &str = "render header source shape or data flow mismatch";

/// Declaration identities from the authorized host table. Multiple roles
/// with the same primitive signature still require distinct authorities.
pub(crate) struct Hosts {
    pub(crate) query: l::Id,
    pub(crate) hidden: l::Id,
    pub(crate) checked: l::Id,
    pub(crate) number_text: l::Id,
    pub(crate) text: l::Id,
    pub(crate) set_attribute: l::Id,
    pub(crate) first_child: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Required<'s> {
    pub(crate) declaration: l::Id,
    pub(crate) query_wrapper: l::Id,
    pub(crate) query_host: l::Id,
    pub(crate) optional_helper: l::Id,
    pub(crate) missing_message: &'s str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Site {
    pub(crate) statement: l::Id,
    pub(crate) declaration: l::Id,
}

impl From<&Call<'_>> for Site {
    fn from(call: &Call<'_>) -> Self {
        Self {
            statement: call.site,
            declaration: call.target,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Target<'s> {
    pub(crate) selector: &'s str,
    pub(crate) lookup: Site,
    pub(crate) call: Site,
    pub(crate) host: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct FilterArm<'s> {
    pub(crate) tag: u32,
    pub(crate) selector: &'s str,
    pub(crate) call: Site,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Filters<'s> {
    pub(crate) call: Site,
    /// Unmatched values keep the three initialized false bits.
    pub(crate) arms: [FilterArm<'s>; 3],
    pub(crate) required: Site,
    pub(crate) set_attribute_host: l::Id,
    pub(crate) selected: [(&'s str, &'s str); 2],
    pub(crate) unselected: [(&'s str, &'s str); 2],
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Header<'s> {
    pub(crate) view: Site,
    /// Ordered predicates: total == 0, total == 0, active == total.
    pub(crate) hidden: [Target<'s>; 3],
    /// The condition is total != 0 && active == 0.
    pub(crate) toggle: Target<'s>,
    pub(crate) number: Target<'s>,
    pub(crate) suffix: Target<'s>,
    pub(crate) singular: &'s str,
    pub(crate) plural: &'s str,
    pub(crate) filters: Filters<'s>,
    pub(crate) list: Target<'s>,
    pub(crate) required: Required<'s>,
    pub(crate) element: l::Id,
    /// Locals entering the unchecked row-loop scope.
    pub(crate) page_local: l::Id,
    pub(crate) list_local: l::Id,
    pub(crate) child_local: l::Id,
    pub(crate) cursor_local: l::Id,
    pub(crate) row_loop_site: l::Id,
}

struct Context<'a, 's> {
    source: &'s l::Source,
    declarations: BTreeMap<l::Id, &'s l::Declaration>,
    records: &'a RecordContext<'s>,
    hosts: &'a Hosts,
    u32_copy: Value,
    bool_copy: Value,
    consumers: Option<checked::Consumers>,
}

fn require(condition: bool) -> Result<()> {
    condition.then_some(()).ok_or_else(|| SHAPE.into())
}

impl<'a, 's> Context<'a, 's> {
    fn new(
        source: &'s l::Source,
        records: &'a RecordContext<'s>,
        hosts: &'a Hosts,
    ) -> Result<Self> {
        let mut declarations = BTreeMap::new();
        for declaration in source.translated.fun_decls.iter().flatten() {
            require(
                declarations
                    .insert(declaration.def_id, declaration)
                    .is_none(),
            )?;
        }
        let authorities = [
            hosts.query,
            hosts.hidden,
            hosts.checked,
            hosts.number_text,
            hosts.text,
            hosts.set_attribute,
            hosts.first_child,
        ];
        require(
            !source.has_errors
                && source.charon_version == "0.1.343"
                && source.translated.preset == "Aeneas"
                && records.shared_profile == Some(source.translated.pointer_width()?)
                && authorities.into_iter().collect::<BTreeSet<_>>().len() == authorities.len()
                && authorities
                    .iter()
                    .all(|id| records.host_regions.contains_key(id)),
        )?;
        // Promoted strings must come from the same source document.
        let mut globals = BTreeSet::new();
        for global in source.translated.global_decls.iter().flatten() {
            require(
                globals.insert(global.def_id)
                    && records
                        .promoted_globals
                        .get(&global.def_id)
                        .is_some_and(|original| std::ptr::eq(*original, global)),
            )?;
        }
        Ok(Self {
            source,
            declarations,
            records,
            hosts,
            u32_copy: readonly_host_leaf::copy_u32(source)?,
            consumers: None,
            bool_copy: readonly_host_leaf::copy_bool(source)?,
        })
    }

    fn decl(&self, id: l::Id) -> Result<&'s l::Declaration> {
        self.declarations
            .get(&id)
            .copied()
            .ok_or_else(|| SHAPE.into())
    }

    fn leaf(
        &self,
        call: &Call<'s>,
        host: l::Id,
        input_count: usize,
        out: &Output,
        receiver: l::Id,
    ) -> Result<()> {
        let declaration = self.decl(call.target)?;
        let leaf = readonly_host_leaf::check(self.source, declaration, self.records)?;
        let arguments: Vec<_> = std::iter::once(Input::ReceiverField(0))
            .chain((1..input_count).map(Input::Argument))
            .collect();
        require(
            call.out["ty"] == declaration.signature["output"]
                && leaf.receiver == receiver
                && leaf.host == host
                && &leaf.result == out
                && leaf.arguments == arguments
                && leaf.static_text_argument.is_none(),
        )
    }

    fn lookup(&self, frame: &Frame<'s>, steps: &mut Steps<'s>) -> Result<(&'s str, Call<'s>)> {
        let (source, selector) = frame.literal(steps.next()?, self.records)?;
        let argument = frame.text_loan(steps.next()?, source)?;
        let required = frame.call(steps.next()?, &[move_(argument)], 1)?;
        Ok((selector, required))
    }
}

struct HeaderCleanup<'a, 's> {
    frame: &'a Frame<'s>,
    page: &'s Value,
    releases: Releases,
    cleanup_slots: [l::Id; 3],
    panic_id: l::Id,
}

impl HeaderCleanup<'_, '_> {
    fn edge(&self, call: &Call<'_>) -> Result<()> {
        let [first, rest @ ..] = rows(call.unwind)? else {
            return Err(SHAPE.into());
        };
        let drop = &first["kind"]["Drop"];
        let ty: l::Untagged<l::Type> =
            serde_json::from_value(self.page["ty"].clone()).map_err(|_| SHAPE)?;
        let l::Type::Adt(adt) = ty.get() else {
            return Err(SHAPE.into());
        };
        require(
            &drop["place"] == self.page
                && self
                    .releases
                    .accepts(adt, &drop["fn_ptr"], &drop["kind"], self.frame.bound)?,
        )?;
        self.frame.end_storage(&drop["on_unwind"],&self.cleanup_slots,
            &json!({"UnwindTerminate":["InCleanup",{"id":self.panic_id,"generics":args(json!([]))}]}))?;
        self.frame.end_storage(
            &json!({"statements":rest}),
            &self.cleanup_slots,
            &json!("UnwindResume"),
        )
    }
}

fn initial_cleanup(frame: &Frame<'_>, call: &Call<'_>, prefix: &[Value]) -> Result<[l::Id; 3]> {
    let [scratch, _, _, _] = rows(call.unwind)? else {
        return Err(SHAPE.into());
    };
    let scratch = id(&scratch["kind"]["StorageDead"])?;
    require(
        scratch > 2
            && frame.ty(scratch)? == &u32_ty()
            && prefix
                .iter()
                .all(|row| super::local_place_occurrences(row, scratch) == 0),
    )?;
    let slots = [scratch, 2, 1];
    frame.end_storage(call.unwind, &slots, &json!("UnwindResume"))?;
    Ok(slots)
}

pub(crate) fn check<'s>(
    source: &'s l::Source,
    declaration: &'s l::Declaration,
    view: &LiveView<'s>,
    records: &RecordContext<'s>,
    hosts: &Hosts,
) -> Result<Header<'s>> {
    check_with_results(source, declaration, view, records, hosts, None)
}

pub(crate) fn check_with_results<'s>(
    source: &'s l::Source,
    declaration: &'s l::Declaration,
    view: &LiveView<'s>,
    records: &RecordContext<'s>,
    hosts: &Hosts,
    consumers: Option<checked::Consumers>,
) -> Result<Header<'s>> {
    let mut cx = Context::new(source, records, hosts)?;
    cx.consumers = consumers;
    require(
        std::ptr::eq(cx.decl(declaration.def_id)?, declaration)
            && std::ptr::eq(cx.decl(view.declaration().def_id)?, view.declaration()),
    )?;
    let frame = Frame::new(declaration, 2, 2)?;
    let loop_position = frame
        .root
        .iter()
        .position(|row| row["kind"].get("Loop").is_some())
        .ok_or(SHAPE)?;
    let mut steps = Steps::new(&frame.root[..loop_position]);
    let model = &view.declaration().signature["inputs"][0]["Untagged"]["Ref"][1];
    frame.ref_type(frame.ty(1)?, model)?;
    let editing = &frame.ty(2)?["Untagged"]["Ref"][1];
    let editing_adt: l::Untagged<l::Type> =
        serde_json::from_value(editing.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(editing_adt) = editing_adt.get() else {
        return Err(SHAPE.into());
    };
    require(
        cx.records
            .optional_payload(editing_adt)?
            .is_some_and(|payload| {
                matches!(
                    super::ty(payload.get()),
                    Ok(core_ir::Type::UInt(core_ir::UInt::U32))
                )
            }),
    )?;
    let borrow = frame.unit_loan(
        steps.next()?,
        &project(&frame.place(1)?, json!("Deref"), model),
    )?;
    let view_call = frame.call(steps.next()?, &[move_(borrow)], 1)?;
    let page = view_call.out;
    require(
        view_call.target == view.declaration().def_id
            && page["ty"] == view.declaration().signature["output"],
    )?;
    let cleanup = HeaderCleanup {
        frame: &frame,
        page,
        cleanup_slots: initial_cleanup(&frame, &view_call, &frame.root[..loop_position])?,
        releases: Releases::identify_records(
            source,
            records,
            &BTreeSet::from([view.roles().output_type]),
        ),
        panic_id: l::generated_destruct::panic_in_cleanup(source)?.ok_or(SHAPE)?,
    };
    let total = field(page, 2, &u32_ty());
    let active = field(page, 1, &u32_ty());
    let copied = frame.copy(steps.next()?, &total, &cx.u32_copy)?;
    let empty = frame.eq(steps.next()?, copied, u32_value(0))?;
    let (selector, first) = cx.lookup(&frame, &mut steps)?;
    let element = nominal(&first.out["ty"])?;
    let required_id = first.target;
    let element_ty = &first.out["ty"];
    let check_lookup = |call: &Call<'s>| {
        require(call.target == required_id && &call.out["ty"] == element_ty)?;
        cleanup.edge(call)
    };
    let hide = |selector,
                lookup: Call<'s>,
                steps: &mut Steps<'s>,
                compare_counts: bool|
     -> Result<Target<'s>> {
        check_lookup(&lookup)?;
        let loan = frame.unit_loan(steps.next()?, lookup.out)?;
        let predicate = if compare_counts {
            let left = frame.copy(steps.next()?, &active, &cx.u32_copy)?;
            let right = frame.copy(steps.next()?, &total, &cx.u32_copy)?;
            frame.eq(steps.next()?, left, move_(right))?
        } else {
            frame.copy(steps.next()?, empty, &cx.bool_copy)?
        };
        let call = frame.call(steps.next()?, &[move_(loan), move_(predicate)], 1)?;
        require(call.out["ty"] == *frame.ty(0)?)?;
        cleanup.edge(&call)?;
        cx.leaf(&call, hosts.hidden, 2, &Output::Unit, element)?;
        Ok(Target {
            selector,
            lookup: (&lookup).into(),
            call: (&call).into(),
            host: hosts.hidden,
        })
    };
    let first_hidden = hide(selector, first, &mut steps, false)?;
    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    let second_hidden = hide(selector, lookup, &mut steps, false)?;
    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    let third_hidden = hide(selector, lookup, &mut steps, true)?;

    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    check_lookup(&lookup)?;
    let loan = frame.unit_loan(steps.next()?, lookup.out)?;
    let copied = frame.copy(steps.next()?, empty, &cx.bool_copy)?;
    let [mut yes, mut no] = bool_switch(steps.next()?, copied)?;
    let result = frame.use_(yes.next()?, bool_value(false), &bool_ty())?;
    yes.done()?;
    let copied = frame.copy(no.next()?, &active, &cx.u32_copy)?;
    require(frame.eq(no.next()?, copied, u32_value(0))? == result)?;
    no.done()?;
    let checked = frame.call(steps.next()?, &[move_(loan), move_(result)], 1)?;
    cleanup.edge(&checked)?;
    cx.leaf(&checked, hosts.checked, 2, &Output::Unit, element)?;
    let toggle = Target {
        selector,
        lookup: (&lookup).into(),
        call: (&checked).into(),
        host: hosts.checked,
    };

    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    check_lookup(&lookup)?;
    let loan = frame.unit_loan(steps.next()?, lookup.out)?;
    let copied = frame.copy(steps.next()?, &active, &cx.u32_copy)?;
    let count = frame.call(steps.next()?, &[move_(loan), move_(copied)], 1)?;
    cleanup.edge(&count)?;
    cx.leaf(&count, hosts.number_text, 2, &Output::Unit, element)?;
    let number = Target {
        selector,
        lookup: (&lookup).into(),
        call: (&count).into(),
        host: hosts.number_text,
    };

    let copied = frame.copy(steps.next()?, &active, &cx.u32_copy)?;
    let one_active = frame.eq(steps.next()?, copied, u32_value(1))?;
    let [mut yes, mut no] = bool_switch(steps.next()?, one_active)?;
    let (suffix, singular) = frame.literal(yes.next()?, records)?;
    yes.done()?;
    let (source_suffix, plural) = frame.literal(no.next()?, records)?;
    require(frame.text_loan(no.next()?, source_suffix)? == suffix)?;
    no.done()?;
    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    check_lookup(&lookup)?;
    let loan = frame.unit_loan(steps.next()?, lookup.out)?;
    let suffix_input = frame.text_loan(steps.next()?, suffix)?;
    let text = frame.call(steps.next()?, &[move_(loan), move_(suffix_input)], 2)?;
    cleanup.edge(&text)?;
    cx.leaf(&text, hosts.text, 2, &Output::Unit, element)?;
    let suffix = Target {
        selector,
        lookup: (&lookup).into(),
        call: (&text).into(),
        host: hosts.text,
    };

    let filter_ty = json!({"Untagged":{"Adt":{"id":view.roles().filter_type,"builtin":null,"generics":args(json!([]))}}});
    let mut enums = Enums::identify(source);
    let copied = frame.copy_filter(steps.next()?, &field(page, 3, &filter_ty), &mut enums)?;
    let select = frame.call(steps.next()?, &[move_(copied)], 0)?;
    cleanup.edge(&select)?;
    let filters = filter::check(&cx, &select, &filter_ty, required_id, element)?;
    let (selector, lookup) = cx.lookup(&frame, &mut steps)?;
    check_lookup(&lookup)?;
    let loan = frame.unit_loan(steps.next()?, lookup.out)?;
    let child = frame.call(steps.next()?, &[move_(loan)], 1)?;
    cleanup.edge(&child)?;
    let leaf = readonly_host_leaf::check(source, cx.decl(child.target)?, records)?;
    let Output::OptionalRecord { record, helper } = leaf.result else {
        return Err(SHAPE.into());
    };
    require(record == element)?;
    cx.leaf(
        &child,
        hosts.first_child,
        1,
        &Output::OptionalRecord { record, helper },
        element,
    )?;
    let list = Target {
        selector,
        lookup: (&lookup).into(),
        call: (&child).into(),
        host: hosts.first_child,
    };
    let cursor = frame.use_(steps.next()?, u32_value(0), &u32_ty())?;
    steps.done()?;
    let required = lookup::check(&cx, required_id, element_ty, &child.out["ty"], helper)?;
    frame.check_scope(&frame.root[..loop_position], 2, &[])?;
    Ok(Header {
        view: (&view_call).into(),
        hidden: [first_hidden, second_hidden, third_hidden],
        toggle,
        number,
        suffix,
        singular,
        plural,
        filters,
        list,
        required,
        element,
        page_local: local(page)?,
        list_local: local(lookup.out)?,
        child_local: local(child.out)?,
        cursor_local: local(cursor)?,
        row_loop_site: id(&frame.root[loop_position]["id"])?,
    })
}

#[cfg(test)]
mod tests;
