//! Scalarize a closed chars()/enumerate() traversal into ordinary Core
//! blocks. A char local denotes the current Unicode scalar. No iterator,
//! mutable loan or UTF-16 index crosses the public boundary.
use super::{Intrinsics, Result, args, checked_string, l, nominals, slot};
use crate::scalar_core::{ranges::evidence as e, readonly_host_leaf as copy, vectors};
use core_ir::{self as c, Operation as Op, Type, UInt, ValueId as Id};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

mod evidence;
mod flow;
mod peek;

const BAD: &str = "expected a closed traversal of str::chars";
const DISPATCH: &str = "invalid str::chars iterator or method identity";
const ACTION: &str = "unsupported char loop action";
const CLEANUP: &str = "unexpected char loop cleanup";
const WORD: Type = Type::UInt(UInt::U32);
const INDEX: Type = Type::UInt(UInt::Usize);
const VEC: Type = Type::Vector(c::VectorElement::UInt(UInt::U32));
fn id(x: &Value) -> Result<usize> {
    x.as_u64()
        .and_then(|v| v.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn char_ty() -> Value {
    json!({"Untagged":{"Scalar":"Char"}})
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn word(width: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}
fn unit() -> Value {
    json!({"Untagged":{"Adt":{"id":0,"generics":args(json!([])),"builtin":"Tuple"}}})
}
fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
fn body() -> Value {
    json!({"Body":0})
}
fn borrow(ty: &Value, region: Value, mode: &str) -> Value {
    json!({"Untagged":{"Ref":[region,ty,mode]}})
}
fn project(place: Value, field: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[place,field]},"ty":ty})
}
fn block(v: &Value) -> Result<Vec<&Value>> {
    Ok(v["statements"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .map(|s| &s["kind"])
        .collect())
}
fn local(p: &Value) -> Result<usize> {
    id(&p["kind"]["Local"])
}
fn moved(arg: &Value) -> Result<usize> {
    local(&arg["Move"])
}
fn func(call: &Value) -> &Value {
    &call["call"]["func"]["Regular"]
}
fn char_type(n: usize, r: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":n,"builtin":null,"generics":args(json!([r]))}}})
}

pub(in crate::compilation) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    d.body["Structured"]["locals"]["locals"].as_array().is_some_and(|slots|slots.iter().any(|s|{
        id(&s["ty"]["Untagged"]["Adt"]["id"]).ok().and_then(|n|source.translated.type_decls.get(n))
            .and_then(Option::as_ref).is_some_and(|d|matches!(d.item_meta.name.as_slice(),
                [a,b,c,d] if [a,b,c,d].map(l::PathPart::ident)==[Some("core"),Some("str"),Some("iter"),Some("Chars")]))
    }))
}

struct Frame<'a> {
    source: &'a l::Source,
    slots: &'a [Value],
    output: Type,
    owner: usize,
    // Compiler-hoisted scalar result slots are live across the loop.
    // Their values must be consumed before returning to its header.
    scratch: BTreeSet<usize>,
    text: &'a Intrinsics,
    vectors: vectors::Intrinsics,
}

impl Frame<'_> {
    fn place(&self, i: usize) -> Value {
        slot(i, &self.slots[i])
    }
    fn ty(&self, i: usize) -> &Value {
        &self.slots[i]["ty"]
    }
    fn check(&self, ok: bool) -> Result<()> {
        if ok { Ok(()) } else { Err(BAD.into()) }
    }
    fn reference(&self, dst: usize, place: Value, kind: &str) -> Result<Value> {
        let mode = if kind == "Shared" { "Shared" } else { "Mut" };
        self.check(self.ty(dst) == &borrow(&place["ty"], body(), mode))?;
        let metadata = if kind == "Shared" && place["ty"] == self.ty(1)["Untagged"]["Ref"][1] {
            json!({"Read":project(self.place(1),json!("PtrMetadata"),&e::usize_type())})
        } else {
            json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit()}}})
        };
        Ok(
            json!({"Assign":[self.place(dst),{"Ref":{"place":place,"kind":kind,"ptr_metadata":metadata}}]}),
        )
    }
    fn reborrow(&self, dst: usize, src: usize, kind: &str) -> Result<Value> {
        let p = project(
            self.place(src),
            json!("Deref"),
            &self.ty(src)["Untagged"]["Ref"][1],
        );
        self.reference(dst, p, kind)
    }
    fn copy(&self, ty: &Value) -> Result<Value> {
        if ty == &char_ty() {
            copy::copy_char(self.source)
        } else if ty == &e::usize_type() {
            copy::copy_usize(self.source)
        } else if ty == &word("U8") {
            copy::copy_u8(self.source)
        } else if ty == &word("U32") {
            copy::copy_u32(self.source)
        } else if ty == &boolean() {
            copy::copy_bool(self.source)
        } else {
            Err(ACTION.into())
        }
    }
    fn use_copy(&self, dst: usize, place: Value) -> Result<Value> {
        self.check(self.ty(dst) == &place["ty"])?;
        let witness = self.copy(self.ty(dst))?;
        Ok(json!({"Assign":[self.place(dst),{"Use":[{"Copy":[place,witness]},"Yes"]}]}))
    }
    fn use_move(&self, dst: usize, src: usize) -> Value {
        json!({"Assign":[self.place(dst),{"Use":[{"Move":self.place(src)},"Yes"]}]})
    }
    fn call(&self, k: &Value, dst: usize, inputs: &[usize]) -> Result<()> {
        let call = &k["Call"];
        let args: Vec<_> = inputs
            .iter()
            .map(|&i| json!({"Move":self.place(i)}))
            .collect();
        self.check(
            *k == json!({"Call":{"dest":self.place(dst),"call":{"safety":"Inherit",
            "func":{"Regular":func(call)},"args":args},"on_unwind":call["on_unwind"]}}),
        )?;
        self.cleanup(&call["on_unwind"], dst != self.owner)
    }
    fn branch<'a>(&self, k: &'a Value, test: usize) -> Result<(Vec<&'a Value>, Vec<&'a Value>)> {
        let s = &k["Switch"];
        let [yes, no] = s["branches"].as_array().ok_or(BAD)?.as_slice() else {
            return Err(BAD.into());
        };
        self.check(
            self.ty(test) == &boolean()
                && *k
                    == json!({"Switch":{"data":{
            "scrutinee":{"Value":{"Move":self.place(test)}},
            "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean()}},1]],"fallback":0
        },"branches":[yes,no]}}),
        )?;
        Ok((block(yes)?, block(no)?))
    }
    // Check the compiler-owned cursor, its two-phase next loan and the
    // discriminant arms before exposing just the Some body to the user CFG.
    fn loop_body<'a>(&self, seq: &[&'a Value], base: usize) -> Result<Loop<'a>> {
        let enumerate = matches!(seq.len(), 18 | 19);
        // Omitting the semicolon after a tail push creates an extra
        // loop-local unit result. Every path must initialize the slot.
        let has_unit = matches!(seq.len(), 16 | 19);
        let code = base + 2 + usize::from(enumerate);
        let iter = code + 1;
        let tail_unit = has_unit.then_some(iter + 1);
        let item = iter + 1 + usize::from(has_unit);
        let first = item + 3;
        let ch = first + usize::from(enumerate);
        self.check(self.slots.len() > ch && matches!(seq.len(), 15 | 16 | 18 | 19))?;
        if let Some(tmp) = tail_unit {
            self.check(self.ty(tmp) == &unit())?;
        }
        let mut s = seq.iter().copied();
        for i in base..=code {
            self.check(s.next() == Some(&json!({"StorageLive":i})))?
        }
        self.check(s.next() == Some(&self.reborrow(code, 1, "Shared")?))?;
        let chars = s.next().ok_or(BAD)?;
        self.call(chars, code - 1, &[code])?;
        self.check(s.next() == Some(&json!({"StorageDead":code})))?;
        let adapter = if enumerate {
            let a = s.next().ok_or(BAD)?;
            self.call(a, base + 1, &[base + 2])?;
            self.check(s.next() == Some(&json!({"StorageDead":base+2})))?;
            Some(func(&a["Call"]))
        } else {
            None
        };
        let into = s.next().ok_or(BAD)?;
        self.call(into, base, &[base + 1])?;
        self.check(
            s.next() == Some(&json!({"StorageDead":base+1}))
                && s.next() == Some(&json!({"StorageLive":iter}))
                && s.next() == Some(&self.use_move(iter, base))
                && self.ty(iter) == self.ty(base)
                && self.ty(base) == self.ty(base + 1),
        )?;
        let k = s.next().ok_or(BAD)?;
        self.check(k.as_object().is_some_and(|v| v.len() == 1))?;
        let actions = block(&k["Loop"])?;
        let outer = s.collect::<Vec<_>>();
        let mut code = actions.iter().copied();
        for i in iter + 1..=item + 2 {
            self.check(code.next() == Some(&json!({"StorageLive":i})))?
        }
        self.check(
            code.next() == Some(&self.reference(item + 2, self.place(iter), "Mut")?)
                && code.next() == Some(&self.reborrow(item + 1, item + 2, "TwoPhaseMut")?),
        )?;
        let next = code.next().ok_or(BAD)?;
        self.call(next, item, &[item + 1])?;
        self.iterator(
            iter,
            item,
            func(&chars["Call"]),
            adapter,
            func(&into["Call"]),
            func(&next["Call"]),
        )?;
        self.check(code.next() == Some(&json!({"StorageDead":item+1})))?;
        let switch = code.next().ok_or(BAD)?;
        let [none, some] = switch["Switch"]["branches"]
            .as_array()
            .ok_or(BAD)?
            .as_slice()
        else {
            return Err(BAD.into());
        };
        let disc = |i: usize| {
            json!([{"Untagged":{"kind":{"Discriminant":[self.ty(item)["Untagged"]["Adt"],i]},
            "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},i])
        };
        self.check(
            *switch
                == json!({"Switch":{"data":{"scrutinee":{"Discriminant":self.place(item)},
            "branches":[disc(0),disc(1)],"fallback":null},"branches":[none,some]}})
                && block(none)? == [&json!({"Break":0})],
        )?;
        let mut body = block(some)?;
        body.extend(code);
        let mut body = body.into_iter();
        let inner = if enumerate {
            e::enumerated(&char_ty())
        } else {
            char_ty()
        };
        let payload = project(self.place(item), json!({"Field":[1,0]}), &inner);
        for i in first..=ch {
            let ty = if i == ch { char_ty() } else { e::usize_type() };
            let field = if enumerate {
                project(payload.clone(), json!({"Field":[null,i-first]}), &ty)
            } else {
                payload.clone()
            };
            self.check(
                body.next() == Some(&json!({"StorageLive":i}))
                    && body.next() == Some(&self.use_copy(i, field)?),
            )?;
        }
        let retire = [item + 2, item]
            .into_iter()
            .chain(tail_unit)
            .chain([iter, base]);
        for (step, i) in outer.into_iter().zip(retire) {
            self.check(*step == json!({"StorageDead":i}))?
        }
        let mut body = body.collect::<Vec<_>>();
        self.check(body.pop() == Some(&json!({"Continue":0})))?;
        for i in tail_unit
            .into_iter()
            .chain([item, item + 2])
            .chain(first..=ch)
        {
            self.check(body.pop() == Some(&json!({"StorageDead":i})))?
        }
        Ok(Loop {
            body,
            tail_unit,
            ch,
            index: enumerate.then_some(first),
        })
    }
}

struct Loop<'a> {
    tail_unit: Option<usize>,
    body: Vec<&'a Value>,
    ch: usize,
    index: Option<usize>,
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
) -> Result<c::Function> {
    let mut b = d.body["Structured"].clone();
    let limit = b["bound_body_regions"].as_u64().ok_or(BAD)?;
    super::check_regions(&mut b, limit).map_err(|_| BAD)?;
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let arity = id(&b["locals"]["arg_count"])?;
    if slots.len() > 256
        || slots.len() < 4
        || !matches!(arity, 1 | 2)
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
                && (i == 0 || i > arity || s["mutable"] == false)
        })
    {
        return Err(BAD.into());
    }
    let str_ty = &slots[1]["ty"]["Untagged"]["Ref"][1];
    let view: l::Untagged<l::Type> = serde_json::from_value(str_ty.clone()).map_err(|_| BAD)?;
    text.standalone_text(source, id(&str_ty["Untagged"]["Adt"]["id"])?)?;
    let parameter = borrow(str_ty, free(0), "Shared");
    let mut inputs = vec![&parameter];
    let flag = boolean();
    if arity == 2 {
        inputs.push(&flag)
    }
    let out = &slots[0]["ty"];
    let owner = arity + 1;
    if !text.canonical_str(view.get())
        || slots[1]["ty"] != borrow(str_ty, body(), "Shared")
        || (arity == 2 && slots[2]["ty"] != flag)
        || d.signature != nominals::signature(&inputs, out)
        || json!(d.generics) != nominals::binders(true)
    {
        return Err(BAD.into());
    }
    let vectors = vectors::Intrinsics::identify(source)?;
    let ty: l::Untagged<l::Type> = serde_json::from_value(out.clone()).map_err(|_| BAD)?;
    let steps = block(&b["body"])?;
    // A single observation starts with one shared source loan and
    // a two-phase loan of its fresh cursor, never an IntoIterator loop.
    if arity == 1 && (5..=8).contains(&slots.len()) && peek::candidate(&steps) {
        return Frame {
            source,
            slots,
            owner,
            output: WORD,
            text,
            vectors,
            scratch: BTreeSet::new(),
        }
        .peek(&steps);
    }
    let output = if out == &word("U32") {
        WORD
    } else if out == &e::usize_type() {
        INDEX
    } else if text.is_string(ty.get()) {
        checked_string(source, text, out)?;
        Type::String
    } else if vectors
        .element(ty.get())?
        .is_some_and(|v| v.get().unsigned("U32"))
    {
        VEC
    } else {
        return Err(BAD.into());
    };
    let mut frame = Frame {
        scratch: BTreeSet::new(),
        source,
        slots,
        output,
        owner,
        text,
        vectors,
    };
    if arity == 1 && matches!(output, WORD | INDEX) && slots.len() <= 5 {
        return frame.lower_count(&steps);
    }
    frame.check(
        output != INDEX
            && slots.len() >= 12
            && slots[owner]["ty"] == *out
            && slots[owner]["mutable"] == true,
    )?;
    frame.lower(&steps)
}
