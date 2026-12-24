//! Borrowed parser callees must consume the exact markers used to
//! construct the row. Bind the two tag spellings to their numeric meanings.
use super::*;

fn local_reader(cx: &Context<'_>, r: &RecordContext<'_>, id: l::Id) -> Result<Stream> {
    let d = cx
        .source
        .translated
        .fun_decls
        .get(id)
        .and_then(Option::as_ref)
        .ok_or(MISMATCH)?;
    Stream::helper(r, d, 1)
}

fn flags(mut s: Stream, num: l::Id, labels: &[String; 2]) -> Result<()> {
    for (i, label) in labels.iter().enumerate() {
        let input = s.fresh(Borrow(Deref(1)))?;
        let parsed = prefix(&mut s, input, label)?;
        if i == 1 {
            s.take([Store(Local(0), Absent)])?;
        }
        s.take([Else])?;
        let raw = tail(&mut s, parsed)?;
        let rest = s.fresh(Own(raw))?;
        let value = s.fresh(Make(
            num,
            vec![Word(if i == 0 { 1 } else { 0 }), Move(rest)],
        ))?;
        s.take([Drop(rest), Store(Local(0), Present(value)), Drop(value)])?;
        if i == 0 {
            s.take([Return])?;
        }
        s.take([End])?;
    }
    s.take([Return])?;
    s.finish()
}

pub(super) fn check(
    plan: &Reader,
    cx: &Context<'_>,
    r: &RecordContext<'_>,
    w: &Writer,
    ids: (l::Id, l::Id, l::Id),
) -> Result<()> {
    let (read, num, element) = ids;
    let mut s = local_reader(cx, r, read)?;
    let input = s.fresh(Borrow(Deref(1)))?;
    let (first, x) = header(&mut s, input, &w.fields[0])?;
    require(first == num)?;
    let input = view(&mut s, Field(x, 1))?;
    let (flag, y) = header(&mut s, input, &w.fields[1])?;
    require(flag != num)?;
    cx.function(flag, &plan.flag)?;
    let parsed = optional(cx, r, num)?;
    require(optional(cx, r, flag)? == parsed)?;
    flags(local_reader(cx, r, flag)?, parsed, &w.flags)?;
    let input = view(&mut s, Field(y, 1))?;
    let begin = prefix(&mut s, input, &w.fields[2])?;
    s.take([Store(Local(0), Absent), Else])?;
    let rest = tail(&mut s, begin)?;
    let borrowed = s.fresh(Borrow(Deref(rest)))?;
    let (parse_text, item) = s.apply(borrowed)?;
    cx.function(parse_text, &plan.text.0)?;
    cx.record(optional(cx, r, parse_text)?, &plan.text.1)?;
    s.take([Match(item), Else])?;
    let extracted = s.fresh(Take(Payload(item)))?;
    let z = s.fresh(Move(extracted))?;
    s.take([Drop(extracted), Drop(item)])?;
    let input = view(&mut s, Field(z, 1))?;
    let end = prefix(&mut s, input, &w.fields[3])?;
    s.take([Store(Local(0), Absent), Else])?;
    let suffix = s.fresh(Copy(Payload(end)))?;
    let key = s.fresh(Copy(Field(x, 0)))?;
    let word = s.fresh(Copy(Field(y, 0)))?;
    let bit = s.fresh(Equal(word, 1))?;
    let text = s.fresh(Take(Field(z, 0)))?;
    let value = s.fresh(Make(element, vec![Move(key), Move(bit), Move(text)]))?;
    s.take([Drop(text)])?;
    let tail = s.fresh(Copy(Local(suffix)))?;
    let owner = s.fresh(Own(tail))?;
    let record = s.fresh(Make(optional(cx, r, read)?, vec![Move(value), Move(owner)]))?;
    s.take([
        Drop(owner),
        Drop(value),
        Store(Local(0), Present(record)),
        Drop(record),
        End,
        Drop(z),
        Drop(y),
        Drop(x),
        Return,
        End,
        Store(Local(0), Absent),
        Drop(item),
        End,
        Drop(y),
        End,
        End,
        Drop(x),
        End,
        End,
        Return,
    ])?;
    s.finish()
}
