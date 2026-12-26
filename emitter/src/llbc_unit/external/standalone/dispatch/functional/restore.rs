//! Match a guarded borrowed-record import to a fresh owned value.
//! Each length, row and field observation below is independent. Never
//! substitute the value observed by the initial boundary validation.
use super::{Context, MISMATCH, Result, l, require};
use crate::{llbc_unit::external::Projection, scalar_core::RecordContext};
use serde::Deserialize;
use std::collections::BTreeMap;
mod reader;
mod schedule;
mod writer;
use schedule::{Place::*, Step::*, Stream, Value::*};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Restore {
    pub(super) empty: String,
    pub(super) load: String,
    counter: u32,
    initial: (String, u32, String),
    version: String,
    pub(super) reader: Option<reader::Reader>,
    pub(super) writer: Option<writer::Writer>,
}

impl Restore {
    pub(super) fn check(
        &self,
        cx: &Context<'_>,
        records: &RecordContext<'_>,
        projections: &BTreeMap<l::Id, Projection<'_>>,
        roots: (l::Id, l::Id, Option<l::Id>, Option<l::Id>),
        model: l::Id,
        row: l::Id,
    ) -> Result<()> {
        let (empty, load, writer, reader) = roots;
        cx.function(empty, &self.empty)?;
        cx.function(load, &self.load)?;
        let mut maps = projections.values().filter_map(|p| match p {
            Projection::Map(w) => Some(w.roles()),
            _ => None,
        });
        let mut selections = projections.values().filter_map(|p| match p {
            Projection::Select(w) => Some(w.roles()),
            _ => None,
        });
        let map = maps.next().ok_or(MISMATCH)?;
        let sel = selections.next().ok_or(MISMATCH)?;
        require(
            maps.next().is_none()
                && selections.next().is_none()
                && map.input.1 == 0
                && map.next_id.field == 1
                && sel.tail_selector.field == 2
                && map.row_fields.iter().map(|r| r.field).eq([0, 1, 2]),
        )?;
        if let Some(w) = &self.writer {
            w.check(cx, records, writer.ok_or(MISMATCH)?, map.snapshot)?;
        }
        if let Some(r) = &self.reader {
            r.check(
                cx,
                records,
                reader.ok_or(MISMATCH)?,
                self.writer.as_ref().ok_or(MISMATCH)?,
                (map.snapshot, map.saved_task),
            )?;
        }
        let version = map.version_declaration;
        cx.function(version, &self.version)?;
        let (ty, tag, ctor) = &self.initial;
        cx.variant(sel.filter_type, ty, *tag, ctor)?;
        let declaration = |id: l::Id| {
            cx.source
                .translated
                .fun_decls
                .get(id)
                .and_then(Option::as_ref)
                .ok_or(MISMATCH)
        };
        let init = declaration(empty)?;
        let restore = declaration(load)?;
        let signature = |d: &l::Declaration| {
            serde_json::from_value::<l::Signature>(d.signature.clone()).map_err(|_| MISMATCH)
        };
        let sig = signature(restore)?;
        let start = signature(init)?;
        require(
            start.inputs.is_empty()
                && matches!(start.output.get(),l::Type::Adt(a) if a.id==model)
                && matches!(sig.output.get(),l::Type::Adt(a) if a.id==model)
                && matches!(sig.inputs.as_slice(), [arg] if matches!(arg.get(),l::Type::Ref(_,r,l::Mutability::Shared)
                 if matches!(r.get(),l::Type::Adt(a) if a.id==map.snapshot))),
        )?;
        let mut s = Stream::read(records, init, 0)?;
        let rows = s.fresh(New)?;
        let choice = s.fresh(Enum(sel.filter_type, *tag))?;
        s.take([
            Store(
                Local(0),
                Make(model, vec![Move(rows), Word(self.counter), Move(choice)]),
            ),
            Drop(rows),
            Return,
        ])?;
        s.finish()?;
        Self::traversal(Stream::read(records, restore, 1)?, empty, version, row)
    }

    fn traversal(mut s: Stream, empty: l::Id, version: l::Id, row: l::Id) -> Result<()> {
        let input = 1;
        let observed = s.fresh(Copy(Read(input, 0)))?;
        let wanted = s.fresh(Call(version))?;
        let mismatch = s.fresh(Different(observed, wanted))?;
        s.take([If(mismatch), Else])?;
        let limit = s.fresh(Copy(Read(input, 1)))?;
        let zero = s.fresh(Equal(limit, 0))?;
        s.take([If(zero), Else])?;
        let result = s.fresh(Call(empty))?;
        let cursor = s.fresh(Word(0))?;
        let previous = s.fresh(Word(0))?;
        s.take([Loop])?;
        let pos = s.fresh(Copy(Local(cursor)))?;
        let index = s.fresh(Widen(pos))?;
        let list = s.fresh(Borrow(Read(input, 2)))?;
        let length = s.fresh(Len(list))?;
        let in_range = s.fresh(Less(index, length))?;
        s.take([If(in_range), Else])?;
        let next = s.fresh(Copy(Read(input, 1)))?;
        s.take([
            Store(Field(result, 1), Move(next)),
            Store(Local(0), Move(result)),
            Drop(result),
            Return,
            End,
        ])?;

        // Reborrow after the length observation. Keep the original row
        // across the check, owned-string copy, append and final id read.
        let list = s.fresh(Borrow(Read(input, 2)))?;
        let pos = s.fresh(Copy(Local(cursor)))?;
        let index = s.fresh(Widen(pos))?;
        let item = s.fresh(Index(list, index))?;
        let entry = s.fresh(Borrow(Deref(item)))?;
        let field = s.fresh(Borrow(Read(entry, 2)))?;
        let text = s.fresh(View(field))?;
        let borrowed = s.fresh(Borrow(Deref(text)))?;
        let title = s.fresh(Trim(borrowed))?;
        let prev = s.fresh(Copy(Local(previous)))?;
        let key = s.fresh(Copy(Read(entry, 0)))?;
        let increasing = s.fresh(Less(prev, key))?;
        s.take([If(increasing), Else, Break, End])?;
        let key = s.fresh(Copy(Read(entry, 0)))?;
        let limit = s.fresh(Copy(Read(input, 1)))?;
        let valid = s.fresh(Less(key, limit))?;
        s.take([If(valid), Else, Break, End])?;
        let borrowed = s.fresh(Borrow(Deref(title)))?;
        let blank = s.fresh(Empty(borrowed))?;
        s.take([If(blank), Break, Else, End])?;

        let owner = s.fresh(Reserve(Field(result, 0)))?;
        let key = s.fresh(Copy(Read(entry, 0)))?;
        let flag = s.fresh(Copy(Read(entry, 1)))?;
        let borrowed = s.fresh(Copy(Local(title)))?;
        let owned = s.fresh(Own(borrowed))?;
        let value = s.fresh(Make(row, vec![Move(key), Move(flag), Move(owned)]))?;
        s.take([Drop(owned)])?;
        s.fresh(Push(owner, value))?;
        let key = s.fresh(Copy(Read(entry, 0)))?;
        s.take([Store(Local(previous), Move(key))])?;
        let step = s.fresh(Increment(cursor))?;
        s.take([
            Store(Local(cursor), Move(step)),
            Continue,
            End,
            Store(Local(0), Call(empty)),
            Drop(result),
            Return,
            End,
            End,
            Store(Local(0), Call(empty)),
            Return,
        ])?;
        s.finish()
    }
}
