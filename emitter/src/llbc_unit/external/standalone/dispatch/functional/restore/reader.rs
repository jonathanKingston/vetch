//! Check a borrowed-text parser that builds an owned row sequence.
//! Track the None exit at every match, the remaining text, and the
//! append before the next separator. A parser must consume its input.
use super::super::Layout;
use super::schedule::{Place::*, Step::*, Stream, Value::*};
use super::{Context, MISMATCH, RecordContext, Result, l, require, writer::Writer};
use serde::Deserialize;

mod fields;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(in super::super) struct Reader {
    pub(in super::super) root: String,
    number: (String, Layout),
    flag: String,
    text: (String, Layout),
    row: (String, Layout),
    close: String,
    end: String,
}

fn view(s: &mut Stream, from: super::schedule::Place) -> Result<l::Id> {
    let loan = s.fresh(Borrow(from))?;
    let text = s.fresh(View(loan))?;
    s.fresh(Borrow(Deref(text)))
}
fn prefix(s: &mut Stream, src: l::Id, value: &str) -> Result<l::Id> {
    let token = s.fresh(Literal(value.to_owned()))?;
    let matched = s.fresh(Strip(src, token))?;
    s.take([Match(matched)])?;
    Ok(matched)
}

fn tail(s: &mut Stream, matched: l::Id) -> Result<l::Id> {
    let inner = s.fresh(Copy(Payload(matched)))?;
    s.fresh(Copy(Local(inner)))
}

fn header(s: &mut Stream, src: l::Id, token: &str) -> Result<(l::Id, l::Id)> {
    let matched = prefix(s, src, token)?;
    s.take([Store(Local(0), Absent), Else])?;
    let rest = tail(s, matched)?;
    let borrowed = s.fresh(Borrow(Deref(rest)))?;
    let (helper, result) = s.apply(borrowed)?;
    s.take([Match(result), Store(Local(0), Absent), Drop(result), Else])?;
    let payload = s.fresh(Take(Payload(result)))?;
    let record = s.fresh(Move(payload))?;
    s.take([Drop(payload), Drop(result)])?;
    Ok((helper, record))
}

fn replace(s: &mut Stream, rest: l::Id, owner: l::Id) -> Result<()> {
    s.take([Drop(rest), Store(Local(rest), Move(owner)), Drop(owner)])
}

fn optional(cx: &Context<'_>, r: &RecordContext<'_>, id: l::Id) -> Result<l::Id> {
    let d = cx
        .source
        .translated
        .fun_decls
        .get(id)
        .and_then(Option::as_ref)
        .ok_or(MISMATCH)?;
    let sig: l::Signature = serde_json::from_value(d.signature.clone()).map_err(|_| MISMATCH)?;
    require(
        matches!(sig.inputs.as_slice(), [arg] if crate::scalar_core::promoted_str::shared_ref(arg.get())),
    )?;
    let l::Type::Adt(adt) = sig.output.get() else {
        return Err(MISMATCH.into());
    };
    let Some(payload) = r.optional_payload(adt)? else {
        return Err(MISMATCH.into());
    };
    let l::Type::Adt(record) = payload.get() else {
        return Err(MISMATCH.into());
    };
    require(record.builtin.is_none() && record.generics.values().all(Vec::is_empty))?;
    Ok(record.id)
}

impl Reader {
    pub(super) fn check(
        &self,
        cx: &Context<'_>,
        r: &RecordContext<'_>,
        id: l::Id,
        w: &Writer,
        output: (l::Id, l::Id),
    ) -> Result<()> {
        let (snapshot, element) = output;
        cx.function(id, &self.root)?;
        require(
            optional(cx, r, id)? == snapshot && w.end == format!("{}{}", self.close, self.end),
        )?;
        let d = cx.source.translated.fun_decls[id]
            .as_ref()
            .ok_or(MISMATCH)?;
        let mut s = Stream::read(r, d, 1)?;
        let src = s.fresh(Borrow(Deref(1)))?;
        let (num, a) = header(&mut s, src, &w.header[0])?;
        cx.function(num, &self.number.0)?;
        cx.record(optional(cx, r, num)?, &self.number.1)?;
        let src = view(&mut s, Field(a, 1))?;
        let (again, b) = header(&mut s, src, &w.header[1])?;
        require(num == again)?;
        let src = view(&mut s, Field(b, 1))?;
        let open = prefix(&mut s, src, &w.header[2])?;
        s.take([Store(Local(0), Absent), Else])?;
        let part = tail(&mut s, open)?;
        let rest = s.fresh(Own(part))?;
        let rows = s.fresh(New)?;
        let src = view(&mut s, Local(rest))?;
        let close = prefix(&mut s, src, &self.close)?;
        let more = s.fresh(Flag(true))?;
        s.take([Else])?;
        let suffix = tail(&mut s, close)?;
        let after = s.fresh(Own(suffix))?;
        replace(&mut s, rest, after)?;
        s.take([Store(Local(more), Flag(false)), End, Loop])?;
        let test = s.fresh(Copy(Local(more)))?;
        s.take([If(test)])?;
        let src = view(&mut s, Local(rest))?;
        let (read, parsed) = s.apply(src)?;
        require(read != num)?;
        cx.function(read, &self.row.0)?;
        cx.record(optional(cx, r, read)?, &self.row.1)?;
        fields::check(self, cx, r, w, (read, num, element))?;
        s.take([
            Match(parsed),
            Store(Local(0), Absent),
            Drop(parsed),
            Break,
            Else,
        ])?;
        let payload = s.fresh(Take(Payload(parsed)))?;
        let pair = s.fresh(Move(payload))?;
        s.take([Drop(payload), Drop(parsed)])?;
        let list = s.fresh(Reserve(Local(rows)))?;
        let element = s.fresh(Take(Field(pair, 0)))?;
        s.fresh(Push(list, element))?;
        let src = view(&mut s, Field(pair, 1))?;
        let sep = prefix(&mut s, src, &w.separator)?;
        s.take([Store(Local(more), Flag(false))])?;
        let src = view(&mut s, Field(pair, 1))?;
        let close = prefix(&mut s, src, &self.close)?;
        s.take([Store(Local(0), Absent), Drop(pair), Break, Else])?;
        let suffix = tail(&mut s, close)?;
        let owner = s.fresh(Own(suffix))?;
        replace(&mut s, rest, owner)?;
        s.take([Drop(pair), Continue, End, Else])?;
        let suffix = tail(&mut s, sep)?;
        s.take([Store(Local(owner), Own(suffix))])?;
        replace(&mut s, rest, owner)?;
        s.take([Drop(pair), Continue, End, End, Else])?;
        let src = view(&mut s, Local(rest))?;
        let end = prefix(&mut s, src, &self.end)?;
        let complete = s.fresh(Flag(false))?;
        s.take([Else])?;
        let suffix = s.fresh(Copy(Payload(end)))?;
        let remaining = s.fresh(Borrow(Deref(suffix)))?;
        s.take([Store(Local(complete), Empty(remaining)), End])?;
        let test = s.fresh(Copy(Local(complete)))?;
        s.take([If(test)])?;
        let x = s.fresh(Copy(Field(a, 0)))?;
        let y = s.fresh(Copy(Field(b, 0)))?;
        let zs = s.fresh(Move(rows))?;
        let value = s.fresh(Make(snapshot, vec![Move(x), Move(y), Move(zs)]))?;
        s.take([
            Drop(zs),
            Store(Local(0), Present(value)),
            Drop(value),
            Drop(rows),
            Drop(rest),
            Drop(b),
            Drop(a),
            Return,
            Else,
            Store(Local(0), Absent),
            Break,
            End,
            End,
            End,
            Drop(rows),
            Drop(rest),
            End,
            Drop(b),
            End,
            End,
            Drop(a),
            End,
            End,
            Return,
        ])?;
        s.finish()
    }
}
