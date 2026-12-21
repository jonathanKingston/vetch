//! A borrowed record can be formatted without snapshotting its fields.
//! Tie every separator, row access, formatter and move of the growing
//! String to the original body. Normal lowering still checks all drops,
//! string intrinsics and the reachable private formatter bodies.
use super::schedule::{Place::*, Step::*, Stream, Value::*};
use super::{Context, MISMATCH, RecordContext, Result, l, require};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(in super::super) struct Writer {
    pub(in super::super) root: String,
    number: String,
    text: String,
    pub(super) header: [String; 3],
    pub(super) separator: String,
    pub(super) flags: [String; 2],
    pub(super) fields: [String; 4],
    pub(super) end: String,
}

fn literal(s: &mut Stream, value: &str) -> Result<l::Id> {
    let owned = s.fresh(Literal(value.to_owned()))?;
    s.fresh(Borrow(Deref(owned)))
}

fn add_literal(s: &mut Stream, value: l::Id, text: &str) -> Result<l::Id> {
    let part = literal(s, text)?;
    s.fresh(Concat(value, part))
}

fn add_rendered(s: &mut Stream, value: l::Id, rendered: l::Id) -> Result<l::Id> {
    let reference = s.fresh(Borrow(Local(rendered)))?;
    let view = s.fresh(View(reference))?;
    let part = s.fresh(Borrow(Deref(view)))?;
    s.fresh(Concat(value, part))
}

impl Writer {
    pub(super) fn check(
        &self,
        cx: &Context<'_>,
        r: &RecordContext<'_>,
        id: l::Id,
        snapshot: l::Id,
    ) -> Result<()> {
        cx.function(id, &self.root)?;
        let d = cx.source.translated.fun_decls[id]
            .as_ref()
            .ok_or(MISMATCH)?;
        let sig: l::Signature =
            serde_json::from_value(d.signature.clone()).map_err(|_| MISMATCH)?;
        require(
            r.owned_text.is_string(sig.output.get())
                && matches!(sig.inputs.as_slice(), [arg] if matches!(arg.get(),l::Type::Ref(_,inner,l::Mutability::Shared)
                if matches!(inner.get(),l::Type::Adt(a) if a.id==snapshot))),
        )?;
        let mut s = Stream::read(r, d, 1)?;
        let source = 1;
        let head = s.fresh(Literal(self.header[0].clone()))?;
        let start = s.fresh(Own(head))?;
        let first = s.fresh(Copy(Read(source, 0)))?;
        let (number, a) = s.apply(first)?;
        cx.function(number, &self.number)?;
        let a1 = add_rendered(&mut s, start, a)?;
        let b0 = add_literal(&mut s, a1, &self.header[1])?;
        let second = s.fresh(Copy(Read(source, 1)))?;
        let b = s.fresh(Apply(number, second))?;
        let b1 = add_rendered(&mut s, b0, b)?;
        let acc = add_literal(&mut s, b1, &self.header[2])?;
        s.take([Drop(b), Drop(a)])?;
        let i = s.fresh(Word(0))?;
        s.take([Loop])?;
        let pos = s.fresh(Copy(Local(i)))?;
        let wide = s.fresh(Widen(pos))?;
        let rows = s.fresh(Borrow(Read(source, 2)))?;
        let len = s.fresh(Len(rows))?;
        let test = s.fresh(Less(wide, len))?;
        s.take([If(test), Else, Break, End])?;
        let items = s.fresh(Borrow(Read(source, 2)))?;
        let pos = s.fresh(Copy(Local(i)))?;
        let index = s.fresh(Widen(pos))?;
        let row = s.fresh(Index(items, index))?;
        let entry = s.fresh(Borrow(Deref(row)))?;
        let index = s.fresh(Copy(Local(i)))?;
        let sep = s.fresh(Positive(index))?;
        s.take([If(sep)])?;
        let old = s.fresh(Move(acc))?;
        let next = add_literal(&mut s, old, &self.separator)?;
        s.take([
            Drop(acc),
            Store(Local(acc), Move(next)),
            Drop(next),
            Else,
            End,
        ])?;
        let flag = s.fresh(Copy(Read(entry, 1)))?;
        s.take([If(flag)])?;
        let choice = s.fresh(Literal(self.flags[0].clone()))?;
        s.take([Else])?;
        let other = s.fresh(Literal(self.flags[1].clone()))?;
        s.take([Store(Local(choice), Borrow(Deref(other))), End])?;
        let prefix = s.fresh(Move(acc))?;
        let value = add_literal(&mut s, prefix, &self.fields[0])?;
        let key = s.fresh(Copy(Read(entry, 0)))?;
        let digits = s.fresh(Apply(number, key))?;
        let value = add_rendered(&mut s, value, digits)?;
        let value = add_literal(&mut s, value, &self.fields[1])?;
        let choice = s.fresh(Borrow(Deref(choice)))?;
        let value = s.fresh(Concat(value, choice))?;
        let value = add_literal(&mut s, value, &self.fields[2])?;
        let field = s.fresh(Borrow(Read(entry, 2)))?;
        let raw = s.fresh(View(field))?;
        let view = s.fresh(Borrow(Deref(raw)))?;
        let (formatter, quoted) = s.apply(view)?;
        require(formatter != number)?;
        cx.function(formatter, &self.text)?;
        let value = add_rendered(&mut s, value, quoted)?;
        let joined = add_literal(&mut s, value, &self.fields[3])?;
        s.take([
            Drop(acc),
            Store(Local(acc), Move(joined)),
            Drop(joined),
            Drop(quoted),
            Drop(digits),
        ])?;
        let step = s.fresh(Increment(i))?;
        s.take([Store(Local(i), Move(step)), Continue, End])?;
        let final_text = s.fresh(Move(acc))?;
        let suffix = literal(&mut s, &self.end)?;
        s.take([
            Store(Local(0), Concat(final_text, suffix)),
            Drop(acc),
            Return,
        ])?;
        s.finish()
    }
}
