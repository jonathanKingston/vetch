mod cleanup;
mod values;
use super::{
    Context, Id, Result, Value, js, l,
    types::{self, Ty, parse},
};
use js::{Handler, Place, Step, Value as V};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct State {
    // A moved value loses initialization, but its storage can still be the
    // target of a conditional generated drop until StorageDead.
    live: BTreeSet<Id>,
    ready: BTreeSet<Id>,
    known: BTreeMap<Place, Id>,
    returned: bool,
}

impl State {
    fn clear(&mut self, id: Id) {
        self.ready.remove(&id);
        self.known.retain(|p, _| p.0 != id);
    }
    fn merge(&mut self, other: Self) {
        if self.returned {
            *self = other;
        } else if !other.returned {
            self.live.retain(|key| other.live.contains(key));
            self.ready.retain(|key| other.ready.contains(key));
            self.known.retain(|k, v| other.known.get(k) == Some(v));
        }
    }
}
struct Frame<'c, 's> {
    cx: &'c mut Context<'s>,
    decl: &'s l::Declaration,
    locals: Vec<Ty>,
    pointers: BTreeSet<Id>,
    bound: u64,
}

pub(super) fn check<'s>(cx: &mut Context<'s>, d: &'s l::Declaration) -> Result<js::Function> {
    let err = "invalid DOM source frame";
    if !d.item_meta.is_local
        || d.item_meta.is_extern
        || d.item_meta.opacity != "Transparent"
        || !(d.src == "Normal" || d.src.get("InherentImpl").is_some())
    {
        return Err(err.into());
    }
    let (inputs, output) = cx.signature(d)?;
    let l::Body::Structured(body) = parse(&d.body)? else {
        return Err(err.into());
    };
    let raw = &d.body["Structured"];
    let bound = raw["bound_body_regions"].as_u64().ok_or(err)?;
    let args = inputs.len();
    let locals = body
        .locals
        .locals
        .iter()
        .enumerate()
        .map(|(i, x)| {
            if x.index != i {
                return Err(err.into());
            }
            cx.ty(x.ty.get())
        })
        .collect::<Result<Vec<_>>>()?;
    if args != body.locals.arg_count
        || locals.first() != Some(&output)
        || locals.get(1..=args) != Some(inputs.as_slice())
        || inputs.contains(&Ty::Pointer)
        || output == Ty::Pointer
        || locals.len() > 2048
    {
        return Err(err.into());
    }
    let pointers = locals
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (*t == Ty::Pointer).then_some(i))
        .collect();
    let mut frame = Frame {
        cx,
        decl: d,
        locals,
        pointers,
        bound,
    };
    let mut env = State {
        live: (1..=args).collect(),
        ready: (1..=args).collect(),
        known: BTreeMap::new(),
        returned: false,
    };
    let steps = frame.block(&body.body, &raw["body"], &mut env)?;
    if !env.returned || !frame.pointers.is_empty() {
        return Err("unterminated DOM function or unused callback".into());
    }
    Ok(js::Function {
        args,
        locals: frame.locals.len(),
        steps,
    })
}

impl Frame<'_, '_> {
    fn ty(&self, id: Id) -> Result<&Ty> {
        self.locals
            .get(id)
            .ok_or_else(|| "unknown DOM local".into())
    }

    fn callback(&mut self, raw: &[Value], temp: Id, env: &mut State) -> Result<Step> {
        let site = crate::llbc_callback_targets::dom::registration(
            self.cx.source,
            &self.cx.hosts,
            self.decl,
            raw,
            temp,
        )?;
        let host = self.cx.host(site.host)?;
        let kind = match host.parameters.first().map(|p| p.contract.as_str()) {
            Some("fn(&mut state,{raw:u32})") => Handler::Event,
            Some("fn(&mut state,result(text,{name:text}))") => Handler::Fetch,
            _ => return Err("unapproved DOM registration target".into()),
        };
        if host.parameters.len() != 1
            || host.result.contract != "{raw:u32}"
            || self
                .cx
                .app
                .handlers
                .insert(site.target, kind)
                .is_some_and(|prior| prior != kind)
            || !self.pointers.remove(&temp)
            || !env.live.contains(&site.destination)
            || self.ty(site.destination)? == &Ty::Pointer
        {
            return Err("ambiguous DOM callback or state".into());
        }
        self.cx.pending.insert(site.target);
        env.clear(site.destination);
        env.ready.insert(site.destination);
        Ok(Step::Set(
            Place(site.destination, vec![]),
            V::Call(site.host, vec![V::Callback(site.target)]),
        ))
    }

    fn call(&mut self, call: &l::CallStatement, env: &mut State) -> Result<(V, Ty)> {
        let l::Function::Regular(r) = &call.call.func;
        let l::FunctionKind::Fun(id) = r.kind;
        let d = self.cx.decl(id)?;
        if call.call.safety != "Inherit"
            || r.generics.len() != 4
            || r.generics
                .iter()
                .any(|(k, v)| k != "regions" && !v.is_empty())
            || r.generics.get("regions").is_none_or(|v| {
                v.len() != d.generics.get("regions").map_or(0, Vec::len)
                    || v.iter()
                        .any(|r| r["Body"].as_u64().is_none_or(|i| i >= self.bound))
            })
        {
            return Err("invalid DOM call instantiation".into());
        }
        if self
            .cx
            .records
            .owned_text
            .validate_as_str_call(call, true)?
        {
            return Ok((
                self.operand(&call.call.args[0], env)?.0,
                Ty::Ref(Box::new(Ty::Str), false),
            ));
        }
        let (parameters, result) = self.cx.signature(d)?;
        if call.call.args.len() != parameters.len() {
            return Err("wrong DOM call arity".into());
        }
        let args = call
            .call
            .args
            .iter()
            .zip(parameters)
            .map(|(operand, ty)| {
                let (value, observed) = self.operand(operand, env)?;
                if observed != ty || matches!(ty, Ty::Pointer | Ty::Ref(_, true)) {
                    return Err("DOM call argument or authority mismatch".into());
                }
                Ok(value)
            })
            .collect::<Result<Vec<_>>>()?;
        if d.item_meta.is_extern {
            self.cx.host(id)?;
        } else {
            self.cx.pending.insert(id);
        }
        Ok((V::Call(id, args), result))
    }

    fn block(&mut self, block: &l::Block, raw: &Value, env: &mut State) -> Result<Vec<Step>> {
        let invalid = "unexpected DOM statement or storage";
        let raw = raw["statements"].as_array().ok_or(invalid)?;
        let mut body = vec![];
        let mut pos = 0;
        while let Some(st) = block.statements.get(pos) {
            let k = &raw[pos]["kind"];
            if env.returned {
                return Err("unreachable DOM instructions".into());
            }
            use l::StatementKind::*;
            match &st.kind {
                StorageLive(id) if *self.ty(*id)? == Ty::Pointer => {
                    let Some(l::Statement { kind: Call(reg) }) = block.statements.get(pos + 2)
                    else {
                        return Err(invalid.into());
                    };
                    self.cleanup(&reg.on_unwind)?;
                    body.push(self.callback(raw.get(pos..pos + 4).ok_or(invalid)?, *id, env)?);
                    pos += 4;
                    continue;
                }
                StorageLive(id) if *self.ty(*id)? != Ty::Pointer && env.live.insert(*id) => {}
                StorageDead(id) if env.live.remove(id) => env.clear(*id),
                Borrowck(l::Borrowck::FakeRead(place)) => {
                    self.read(place, env)?;
                }
                Assign(dest, rhs) => {
                    let (value, ty) = self.rvalue(rhs, env)?;
                    body.push(self.set(dest, value, ty, env)?);
                }
                Call(call) => {
                    self.cleanup(&call.on_unwind)?;
                    let (value, ty) = self.call(call, env)?;
                    body.push(self.set(&call.dest, value, ty, env)?);
                }
                Drop { place, .. } => {
                    let l::PlaceKind::Local(id) = place.kind else {
                        return Err(invalid.into());
                    };
                    if !env.live.contains(&id) {
                        return Err(invalid.into());
                    }
                    self.release(st, false)?;
                    env.clear(id);
                }
                Switch(s) => body.push(self.branch(s, &k["Switch"], env)?),
                Return if env.ready.contains(&0) => {
                    body.push(Step::Return);
                    env.returned = true;
                }
                _ => return Err(format!("{invalid} at {pos}")),
            }
            pos += 1;
        }
        Ok(body)
    }

    fn branch(&mut self, s: &l::Switch, raw: &Value, env: &mut State) -> Result<Step> {
        let invalid = "expected an exhaustive DOM Boolean or sum match";
        if s.branches.len() != 2 {
            return Err(invalid.into());
        }
        let data = &s.data;
        let mut first = env.clone();
        let mut second = env.clone();
        let (test, yes, no) = match &data.scrutinee {
            l::Scrutinee::Value(v) => {
                let [(tag, i)] = data.branches.as_slice() else {
                    return Err(invalid.into());
                };
                let j = data.fallback.ok_or(invalid)?;
                let l::ConstantKind::Bool(flag) = tag.get().kind else {
                    return Err(invalid.into());
                };
                let (value, ty) = self.operand(v, &mut first)?;
                second = first.clone();
                if ty != Ty::Bool || self.cx.ty(tag.get().ty.get())? != Ty::Bool {
                    return Err(invalid.into());
                }
                if flag { (value, *i, j) } else { (value, j, *i) }
            }
            l::Scrutinee::Discriminant(place) => {
                let (p, ty) = self.read(place, env)?;
                if data.branches.len() != 2 || data.fallback.is_some() {
                    return Err(invalid.into());
                }
                for (index, (tag, _)) in data.branches.iter().enumerate() {
                    let l::ConstantKind::Discriminant(adt, n) = &tag.get().kind else {
                        return Err(invalid.into());
                    };
                    if *n != index
                        || self.cx.adt(adt, types::TYPE_DEPTH)? != ty
                        || !matches!(tag.get().ty.get(),
                            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(w))) if w == "Isize")
                    {
                        return Err(invalid.into());
                    }
                }
                first.known.insert(p.clone(), 0);
                second.known.insert(p.clone(), 1);
                let test = match ty {
                    Ty::Option(_) => V::Binary(js::Op::Eq, Box::new(V::Read(p)), Box::new(V::Null)),
                    Ty::Result(..) => V::HasOk(p),
                    _ => return Err(invalid.into()),
                };
                (test, data.branches[0].1, data.branches[1].1)
            }
        };
        if !matches!((yes, no), (0, 1) | (1, 0)) {
            return Err(invalid.into());
        }
        let left = self.block(&s.branches[yes], &raw["branches"][yes], &mut first)?;
        let right = self.block(&s.branches[no], &raw["branches"][no], &mut second)?;
        first.merge(second);
        *env = first;
        Ok(Step::Branch(test, left, right))
    }
}
