//! Exact, finite straight-line removal schedules. The source declares every
//! selector, receiver, removal and checked consumer. Nothing here identifies
//! a program by a path, event kind, function name, or number of listeners.
use super::*;
use crate::scalar_core::{optional_drops, promoted_str};
use l::Id;
mod frame;
pub(crate) mod named;
use frame::*;

const FIXED: &str = "ordered removal requires the original straight-line loans and calls";
const REMOVE: &str = "ordered removal requires a fresh field capture and standard Vec::remove(0)";
const METHOD: &str = "ordered removal requires the checked receiver/text/removed-handle method";

pub(crate) struct Plan {
    pub(crate) record: Id,
    pub(crate) lookup: Id,
    pub(crate) selector: String,
    pub(crate) steps: Vec<Step>,
}

pub(crate) struct Step {
    pub(crate) field: usize,
    pub(crate) element: Id,
    /// A new receiver is evaluated only *after* removing the row.
    pub(crate) receiver: Option<Id>,
    pub(crate) text: String,
    pub(crate) receiver_field: usize,
    pub(crate) element_field: usize,
    pub(crate) host: Id,
    pub(crate) consume: Id,
}

impl Plan {
    pub(crate) fn callees(&self) -> impl Iterator<Item = Id> + '_ {
        std::iter::once(self.lookup).chain(
            self.steps
                .iter()
                .flat_map(|s| s.receiver.into_iter().chain([s.consume])),
        )
    }
}

fn trivial(source: &l::Source, records: &RecordContext<'_>, ty: &Value) -> Result<Id> {
    let (decl, _) = product(source, ty)?;
    let l::Untagged::Untagged(l::Type::Adt(adt)) =
        serde_json::from_value::<l::Untagged<l::Type>>(ty.clone()).map_err(|_| FIELD)?
    else {
        return Err(FIELD.into());
    };
    wire_drop::Releases::require_trivial_element(source, records, &adt)?;
    Ok(decl.def_id)
}

struct Check<'a, 's> {
    source: &'s l::Source,
    records: &'a RecordContext<'s>,
    owner: &'s Value,
    unit: &'s Value,
    string: &'s Value,
}

struct Removal<'s> {
    field: usize,
    element: &'s Value,
    row: Id,
}

impl<'s> Check<'_, 's> {
    fn remove(&self, f: &mut Frame<'s>) -> Result<Removal<'s>> {
        let row = f.live()?;
        let loan = f.live()?;
        let capture = f.peek()?;
        let field = id(&capture["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1])
            .ok_or(REMOVE)?;
        let (_, fields) = product(self.source, self.owner)?;
        let vector = &fields.get(field).ok_or(REMOVE)?["ty"];
        let typed: l::Untagged<l::Type> =
            serde_json::from_value(vector.clone()).map_err(|_| REMOVE)?;
        let element = self
            .records
            .vectors
            .element_json(typed.get())?
            .ok_or(REMOVE)?;
        let original = &vector["Untagged"]["Adt"]["generics"]["types"][0];
        let vector_id = self.records.vectors.vector.ok_or(REMOVE)?;
        require(original == element && f.ty(row)? == original, REMOVE)?;
        trivial(self.source, self.records, original)?;
        let origin = same_path(f.deref(1)?, json!({"Field":[null,field]}), vector);
        f.borrow(loan, origin, "TwoPhaseMut", self.unit)?;
        let zero = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["Usize","0"]}},"ty":unsigned("Usize")}}});
        let allocator = self.records.vectors.global_allocator.ok_or(REMOVE)?;
        let alloc = json!({"Untagged":{"Adt":{"id":allocator,"generics":empty(),"builtin":null}}});
        let args = [f.moved(loan)?, zero];
        let target = f.call(row, &args, 1, &[original, &alloc], None)?;
        check_standard_vec_method(
            vector_id,
            declaration(self.source, target)?,
            StandardVecMethod::Remove,
        )?;
        f.dead(&[loan])?;
        f.mention(row)?;
        Ok(Removal {
            field,
            element: original,
            row,
        })
    }

    fn method(
        &self,
        decl: &'s l::Declaration,
        receiver: &Value,
        element: &Value,
        result: &Value,
    ) -> Result<(Id, usize, usize)> {
        let params = [
            shared(0, receiver),
            shared(1, self.string),
            shared(2, element),
        ];
        let mut f = Frame::new(decl, &params, result, Some(receiver))?;
        let copy = readonly_host_leaf::copy_u32(self.source)?;
        let (left, receiver_field) = f.read_word(self.source, 1, &copy)?;
        let text = f.live()?;
        f.text_copy(text, 2)?;
        let (right, element_field) = f.read_word(self.source, 3, &copy)?;
        let args = [f.moved(left)?, f.moved(text)?, f.moved(right)?];
        let host = f.call(0, &args, 1, &[], None)?;
        let host_decl = declaration(self.source, host)?;
        let word = unsigned("U32");
        require(
            self.records.host_regions.get(&host) == Some(&1)
                && host_decl.item_meta.is_local
                && host_decl.item_meta.is_extern
                && host_decl.src == "Normal"
                && host_decl.body["Extern"]["definition"] == "Unlinked"
                && host_decl.signature
                    == safe_signature(&[&word, &shared(0, self.string), &word], result)
                && binders(host_decl, true),
            METHOD,
        )?;
        f.dead(&[right, text, left, 3, 2, 1])?;
        f.finish()?;
        Ok((host, receiver_field, element_field))
    }

    // Recognize the two ordered projections separately: the receiver is
    // owned data, the removed element still has a live browser identity.
    fn consume(
        &self,
        f: &mut Frame<'s>,
        removed: Removal<'s>,
        reuse: Option<(&Value, String)>,
    ) -> Result<Step> {
        let effect = f.live()?;
        let result = f.live()?;
        let target = f.live()?;
        let (new_owner, receiver, factory) = if let Some((ty, _)) = &reuse {
            f.borrow(target, f.deref(2)?, "Shared", self.unit)?;
            (None, *ty, None)
        } else {
            let local = f.live()?;
            let ty = f.ty(local)?;
            trivial(self.source, self.records, ty)?;
            let make = f.call(local, &[], 0, &[], None)?;
            ordinary(self.source, make, &[], ty)?;
            f.borrow(target, f.place(local)?, "Shared", self.unit)?;
            (Some(local), ty, Some(make))
        };
        let (text, held, literal) = if let Some((_, kind)) = reuse {
            let text = f.live()?;
            f.text_copy(text, 3)?;
            (text, None, kind)
        } else {
            let (text, held, literal) = f.text(self.records, self.string)?;
            (text, Some(held), literal)
        };
        let observed = f.live()?;
        let original = f.live()?;
        f.borrow(original, f.place(removed.row)?, "Shared", self.unit)?;
        f.borrow(observed, f.deref(original)?, "Shared", self.unit)?;
        let method = f.call(
            result,
            &[f.moved(target)?, f.moved(text)?, f.moved(observed)?],
            3,
            &[],
            None,
        )?;
        let result_ty = f.ty(result)?;
        let l::Untagged::Untagged(l::Type::Adt(adt)) =
            serde_json::from_value::<l::Untagged<l::Type>>(result_ty.clone())
                .map_err(|_| METHOD)?
        else {
            return Err(METHOD.into());
        };
        require(
            self.records.result_payloads(&adt)?.is_some() && adt.generics["types"][0] == *self.unit,
            METHOD,
        )?;
        let (host, receiver_field, element_field) = self.method(
            declaration(self.source, method)?,
            receiver,
            removed.element,
            result_ty,
        )?;
        f.dead(&[observed, text, target])?;
        let consume = f.call(
            effect,
            &[f.moved(result)?],
            0,
            &[],
            Some((result, self.records)),
        )?;
        require(f.ty(effect)? == self.unit, CONSUME)?;
        ordinary(self.source, consume, &[result_ty], self.unit)?;
        f.dead(&[result, original])?;
        if let (Some(held), Some(owner)) = (held, new_owner) {
            f.dead(&[held, owner])?;
        }
        f.dead(&[effect])?;
        Ok(Step {
            field: removed.field,
            element: product(self.source, removed.element)?.0.def_id,
            receiver: factory,
            text: literal,
            receiver_field,
            element_field,
            host,
            consume,
        })
    }

    fn via_helper(&self, f: &mut Frame<'s>, owner: Id) -> Result<Step> {
        let effect = f.live()?;
        let write = f.live()?;
        f.borrow(write, f.deref(1)?, "TwoPhaseMut", self.unit)?;
        let read = f.live()?;
        let held = f.live()?;
        f.borrow(held, f.place(owner)?, "Shared", self.unit)?;
        f.borrow(read, f.deref(held)?, "Shared", self.unit)?;
        let (text, base, literal) = f.text(self.records, self.string)?;
        let helper = f.call(
            effect,
            &[f.moved(write)?, f.moved(read)?, f.moved(text)?],
            3,
            &[],
            None,
        )?;
        require(f.ty(effect)? == self.unit, FIXED)?;
        f.dead(&[text, read, write, base, held, effect])?;
        let params = [
            mutable(self.owner),
            shared(1, f.ty(owner)?),
            shared(2, self.string),
        ];
        let mut helper = Frame::new(declaration(self.source, helper)?, &params, self.unit, None)?;
        let removed = self.remove(&mut helper)?;
        let row = removed.row;
        let step = self.consume(&mut helper, removed, Some((f.ty(owner)?, literal)))?;
        helper.unit(self.unit)?;
        helper.dead(&[row, 3, 2, 1])?;
        helper.finish()?;
        Ok(step)
    }
}

pub(crate) fn candidate(root: &l::Declaration) -> bool {
    let Ok(rows) = statements(&root.body["Structured"]["body"]) else {
        return false;
    };
    rows.iter().any(|s| s["kind"].get("Call").is_some())
        && !rows.iter().any(|s| s["kind"].get("Loop").is_some())
}

pub(crate) fn check<'s>(
    source: &'s l::Source,
    root: &'s l::Declaration,
    records: &RecordContext<'s>,
) -> Result<Plan> {
    require(
        source.charon_version == "0.1.343"
            && source.translated.preset == "Aeneas"
            && !source.has_errors
            && root.item_meta.attr_info.public,
        ROOT,
    )?;
    source.translated.pointer_width()?;
    let owner = &root.signature["inputs"][0]["Untagged"]["Ref"][1];
    let unit = &root.signature["output"];
    let record = product(source, owner)?.0.def_id;
    require(canonical_unit(source, unit), ROOT)?;
    let mut f = Frame::new(root, &[mutable(owner)], unit, None)?;
    let receiver = f.live()?;
    let receiver_type = f.ty(receiver)?;
    trivial(source, records, receiver_type)?;
    let string = &f.peek_live_type()?["Untagged"]["Ref"][1];
    let (text, held, selector) = f.text(records, string)?;
    let lookup = f.call(receiver, &[f.moved(text)?], 1, &[], None)?;
    ordinary(source, lookup, &[&shared(0, string)], receiver_type)?;
    f.dead(&[text])?;
    f.mention(receiver)?;
    f.dead(&[held])?;
    let check = Check {
        source,
        records,
        owner,
        unit,
        string,
    };
    let mut steps = vec![];
    while f.peek_live_type()? == unit {
        require(steps.len() < 255, "ordered removal exceeds the call budget")?;
        steps.push(check.via_helper(&mut f, receiver)?);
    }
    let removed = check.remove(&mut f)?;
    let row = removed.row;
    steps.push(check.consume(&mut f, removed, None)?);
    f.unit(unit)?;
    f.dead(&[row, receiver, 1])?;
    f.finish()?;
    Ok(Plan {
        record,
        lookup,
        selector,
        steps,
    })
}

pub(crate) mod registration;
