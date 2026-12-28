//! Lower storage and branches to a tree of checked SSA blocks. A map loan
//! is represented by its authority only, never by a forgeable scalar ID.
use super::*;
use c::{Block, BlockId, Edge, Instruction, Operation as Op, Terminator, ValueId};
use calls::Method;
use l::{Operand, PlaceKind, Rvalue, StatementKind as S};
use std::collections::BTreeMap;

const BAD: &str = "unsupported text map instruction or borrow";
type Slot = Option<ValueId>;

#[derive(Clone, Default)]
struct State {
    live: BTreeSet<usize>,
    values: BTreeMap<usize, Slot>,
}

impl State {
    fn borrowed(&self, receiver: usize) -> bool {
        self.values
            .iter()
            .any(|(&id, slot)| id != receiver && slot.is_none())
    }
}

struct Lower<'a> {
    types: &'a Types<'a>,
    locals: &'a [l::Local],
    regions: u64,
    receiver: usize,
    next: usize,
    blocks: Vec<Block>,
}

fn region(ty: &l::Type) -> Option<&Value> {
    match ty {
        l::Type::Ref(r, _, _) => Some(r),
        _ => None,
    }
}

impl Lower<'_> {
    fn local(&self, id: usize) -> Result<Ty> {
        let local = self.locals.get(id).ok_or(BAD)?;
        self.types.ty(local.ty.get())
    }
    fn place(&self, p: &l::Place) -> Result<usize> {
        let PlaceKind::Local(id) = p.kind else {
            return Err(BAD.into());
        };
        if self.local(id)? != self.types.ty(p.ty.get())?
            || region(self.locals[id].ty.get()) != region(p.ty.get())
        {
            return Err(BAD.into());
        }
        Ok(id)
    }
    fn fresh(&mut self) -> ValueId {
        let id = ValueId(self.next);
        self.next += 1;
        id
    }
    fn emit(&mut self, out: &mut Vec<Instruction>, operation: Op) -> ValueId {
        let result = self.fresh();
        out.push(Instruction { result, operation });
        result
    }
    fn operand(
        &mut self,
        state: &mut State,
        out: &mut Vec<Instruction>,
        op: &Operand,
    ) -> Result<(Ty, Slot)> {
        let ty = self.types.ty(op.ty())?;
        let slot = match op {
            Operand::Move(p) => {
                let id = self.place(p)?;
                if id == self.receiver && state.borrowed(id) {
                    return Err(BAD.into());
                }
                state.values.remove(&id).ok_or(BAD)?
            }
            Operand::Copy(p, _) if matches!(ty, Ty::Flag | Ty::Word | Ty::Size | Ty::Text) => {
                *state.values.get(&self.place(p)?).ok_or(BAD)?
            }
            Operand::Const(v) => {
                let literal = match (&v.get().kind, ty) {
                    (
                        l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, x)),
                        Ty::Word,
                    ) if width == "U32" => c::Value::UInt {
                        ty: c::UInt::U32,
                        value: x.parse::<u32>().map_err(|_| BAD)?.into(),
                    },
                    (l::ConstantKind::Bool(b), Ty::Flag) => c::Value::Bool(*b),
                    _ => return Err(BAD.into()),
                };
                Some(self.emit(out, Op::Literal(literal)))
            }
            _ => return Err(BAD.into()),
        };
        Ok((ty, slot))
    }
    fn scalar(
        &mut self,
        state: &mut State,
        out: &mut Vec<Instruction>,
        op: &Operand,
        expected: Ty,
    ) -> Result<ValueId> {
        let (ty, slot) = self.operand(state, out, op)?;
        if ty != expected {
            return Err(BAD.into());
        }
        slot.ok_or_else(|| BAD.into())
    }
    fn borrow(&self, state: &State, loan: &l::Borrow, dest: Ty) -> Result<Slot> {
        let PlaceKind::Projection(base, l::Projection::Deref) = &loan.place.kind else {
            return Err(BAD.into());
        };
        let id = self.place(base)?;
        let value = *state.values.get(&id).ok_or(BAD)?;
        match (self.local(id)?, dest, &loan.kind) {
            (Ty::Borrow(mutable), Ty::Borrow(write), kind)
                if id == self.receiver
                    && value.is_none()
                    && (!write || mutable)
                    && matches!(
                        (write, kind),
                        (true, l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut)
                            | (false, l::BorrowKind::Shared)
                    )
                    && self.types.ty(loan.place.ty.get())? == Ty::Map =>
            {
                // Permit only direct, nonoverlapping reborrows of the unique
                // parameter. A moved temporary is retired by its call.
                if state.borrowed(id) {
                    return Err(BAD.into());
                }
                let c = &loan.ptr_metadata["Const"]["Untagged"];
                if loan.ptr_metadata
                    != json!({"Const":{"Untagged":{
                        "kind":{"Adt":[null,[]]},"ty":c["ty"]
                    }}})
                {
                    return Err(BAD.into());
                }
                nominals::unit(self.types.source, &c["ty"])?;
                Ok(None)
            }
            (Ty::Text, Ty::Text, l::BorrowKind::Shared)
                if self.types.text.canonical_str(loan.place.ty.get()) =>
            {
                crate::scalar_core::promoted_str::reborrow(loan)?;
                let read: l::Place =
                    serde_json::from_value(loan.ptr_metadata["Read"].clone()).map_err(|_| BAD)?;
                if !read.ty.get().unsigned("Usize")
                    || !matches!(&read.kind,
                    PlaceKind::Projection(p,l::Projection::PtrMetadata) if self.place(p)?==id)
                {
                    return Err(BAD.into());
                }
                Ok(value)
            }
            _ => Err(BAD.into()),
        }
    }
    fn assign(
        &mut self,
        state: &mut State,
        out: &mut Vec<Instruction>,
        rhs: &Rvalue,
        dest: Ty,
    ) -> Result<Slot> {
        let v = match rhs {
            Rvalue::Ref(loan) => return self.borrow(state, loan, dest),
            Rvalue::Use(op, marker)
                if marker == "Yes"
                    && matches!(dest, Ty::Word | Ty::Size | Ty::Flag | Ty::Prior | Ty::Text) =>
            {
                self.scalar(state, out, op, dest)?
            }
            Rvalue::UnaryOp(l::UnaryOp::Cast(t), op) if t.unsigned("U32") && dest == Ty::Word => {
                let value = self.scalar(state, out, op, Ty::Size)?;
                self.emit(
                    out,
                    Op::Cast {
                        value,
                        target: c::UInt::U32,
                    },
                )
            }
            Rvalue::UnaryOp(l::UnaryOp::Not, op) if dest == Ty::Flag => {
                let value = self.scalar(state, out, op, Ty::Flag)?;
                self.emit(out, Op::Not(value))
            }
            Rvalue::BinaryOp(l::BinaryOp::Add(l::Overflow::Panic), a, b) if dest == Ty::Word => {
                let left = self.scalar(state, out, a, Ty::Word)?;
                let right = self.scalar(state, out, b, Ty::Word)?;
                self.emit(
                    out,
                    Op::Binary {
                        ty: c::UInt::U32,
                        op: c::Arithmetic::Add,
                        overflow: c::Overflow::Checked,
                        left,
                        right,
                    },
                )
            }
            _ => return Err(BAD.into()),
        };
        Ok(Some(v))
    }

    fn call(
        &mut self,
        state: &mut State,
        out: &mut Vec<Instruction>,
        call: &l::CallStatement,
        method: Method,
        dest: Ty,
    ) -> Result<Slot> {
        let args = call.call.args.as_slice();
        if let (Method::Own, [text], Ty::String) = (method, args, dest) {
            // Contents are immutable UTF-8. The owned copy never escapes
            // except as the consumed key of the standard insert operation.
            return self.scalar(state, out, text, Ty::Text).map(Some);
        }
        let (receiver, tail) = args.split_first().ok_or(BAD)?;
        let (ty, token) = self.operand(state, out, receiver)?;
        if token.is_some() || ty != Ty::Borrow(method == Method::Insert) {
            return Err(BAD.into());
        }
        let (capability, arguments) = match (method, tail, dest) {
            (Method::Contains, [label], Ty::Flag) => (
                c::text_maps::CONTAINS,
                vec![self.scalar(state, out, label, Ty::Text)?],
            ),
            (Method::Length, [], Ty::Size) => (c::text_maps::LENGTH, vec![]),
            (Method::Insert, [key, value], Ty::Prior) => (
                c::text_maps::INSERT,
                vec![
                    self.scalar(state, out, key, Ty::String)?,
                    self.scalar(state, out, value, Ty::Word)?,
                ],
            ),
            _ => return Err(BAD.into()),
        };
        Ok(Some(self.emit(
            out,
            Op::HostCall {
                capability,
                arguments,
            },
        )))
    }

    fn branch(&mut self, mut state: State, pending: &[&l::Statement]) -> Result<Edge> {
        // Avoid unbounded duplication of the lexical suffix when a program
        // would need more than a small tree of continuations.
        if self.blocks.len() >= c::text_maps::MAX_BLOCKS {
            return Err("text map branch budget exceeded".into());
        }
        let target = BlockId(self.blocks.len());
        let mut parameters = vec![];
        let mut arguments = vec![];
        for (n, slot) in &mut state.values {
            if let Some(value) = slot {
                let next = self.fresh();
                parameters.push((next, self.local(*n)?.core()?));
                arguments.push(*value);
                *value = next;
            }
        }
        let mut instructions = vec![];
        self.blocks.push(Block {
            parameters,
            instructions: vec![],
            terminator: Terminator::Trap(c::Trap::Explicit),
        });
        for (offset, s) in pending.iter().enumerate() {
            let tail = &pending[offset + 1..];
            let (target_id, value) = match &s.kind {
                S::StorageLive(id) if *id < self.locals.len() && state.live.insert(*id) => continue,
                S::StorageDead(id) if state.live.remove(id) => {
                    if (*id == self.receiver && state.borrowed(*id))
                        || (state.values.remove(id).is_some() && self.local(*id)? == Ty::String)
                    {
                        return Err(BAD.into());
                    }
                    continue;
                }
                S::Borrowck(l::Borrowck::FakeRead(p))
                    if state.values.contains_key(&self.place(p)?) =>
                {
                    continue;
                }
                S::Assign(dest, rv) => {
                    let n = self.place(dest)?;
                    (
                        n,
                        self.assign(&mut state, &mut instructions, rv, self.local(n)?)?,
                    )
                }
                S::Call(call) => {
                    let method = self.types.method(call, self.regions)?;
                    let n = self.place(&call.dest)?;
                    (
                        n,
                        self.call(&mut state, &mut instructions, call, method, self.local(n)?)?,
                    )
                }
                S::Switch(sw) => {
                    let l::Scrutinee::Value(op) = &sw.data.scrutinee else {
                        return Err(BAD.into());
                    };
                    let condition = self.scalar(&mut state, &mut instructions, op, Ty::Flag)?;
                    let [(test, hit)] = sw.data.branches.as_slice() else {
                        return Err(BAD.into());
                    };
                    let l::ConstantKind::Bool(value) = test.get().kind else {
                        return Err(BAD.into());
                    };
                    let miss = sw.data.fallback.ok_or(BAD)?;
                    if self.types.ty(test.get().ty.get())? != Ty::Flag
                        || sw.branches.len() != 2
                        || *hit == miss
                    {
                        return Err(BAD.into());
                    }
                    let edge = |this: &mut Self, n: usize| -> Result<Edge> {
                        let pending = sw
                            .branches
                            .get(n)
                            .ok_or(BAD)?
                            .statements
                            .iter()
                            .chain(tail.iter().copied())
                            .collect::<Vec<_>>();
                        this.branch(state.clone(), &pending)
                    };
                    let yes = edge(self, if value { *hit } else { miss })?;
                    let no = edge(self, if value { miss } else { *hit })?;
                    self.blocks[target.0].instructions = instructions;
                    self.blocks[target.0].terminator = Terminator::Branch { condition, yes, no };
                    return Ok(Edge { target, arguments });
                }
                S::Return => {
                    let result = state.values.get(&0).copied().flatten().ok_or(BAD)?;
                    if state
                        .values
                        .keys()
                        .any(|&i| self.local(i) == Ok(Ty::String))
                    {
                        return Err(BAD.into());
                    }
                    self.blocks[target.0].instructions = instructions;
                    self.blocks[target.0].terminator = Terminator::Return(result);
                    return Ok(Edge { target, arguments });
                }
                _ => return Err(BAD.into()),
            };
            if !state.live.contains(&target_id) || state.values.insert(target_id, value).is_some() {
                return Err(BAD.into());
            }
        }
        Err(BAD.into())
    }
}

pub(super) fn entry(
    types: &Types<'_>,
    d: &l::Declaration,
    name: String,
    width: c::PointerWidth,
) -> Result<Entry> {
    let sig: l::Signature = serde_json::from_value(d.signature.clone()).map_err(|_| INVALID)?;
    let body: l::StructuredBody =
        serde_json::from_value(d.body["Structured"].clone()).map_err(|_| BAD)?;
    let locals = &body.locals.locals;
    let arity = sig.inputs.len();
    if sig.abi != "Rust"
        || sig.is_unsafe != false
        || sig.is_variadic
        || arity != body.locals.arg_count
        || locals.len() <= arity
        || d.generics
            .iter()
            .any(|(k, a)| k != "regions" && !a.is_empty())
    {
        return Err(INVALID.into());
    }
    let declared = d.generics.get("regions").ok_or(INVALID)?;
    let mut used = BTreeSet::new();
    for r in sig.inputs.iter().filter_map(|ty| region(ty.get())) {
        let id = r["Var"]["Free"].as_u64().ok_or(INVALID)?;
        if id >= declared.len() as u64 || r != &json!({"Var":{"Free":id}}) {
            return Err(INVALID.into());
        }
        used.insert(id);
    }
    if used.len() != declared.len()
        || declared.iter().enumerate().any(|(i, r)| {
            r["index"] != i
                || r["variance"] != "Covariant"
                || r["mutability"] != "Unknown"
                || r["late_bound"] != true
        })
    {
        return Err(INVALID.into());
    }
    let regions = d.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or(INVALID)?;
    if locals.iter().enumerate().any(|(i, l)| {
        l.index != i
            || region(l.ty.get()).is_some_and(|r| {
                r["Body"]
                    .as_u64()
                    .is_none_or(|n| n >= regions || r != &json!({"Body":n}))
            })
    }) {
        return Err(INVALID.into());
    }
    let result = types.ty(sig.output.get())?;
    if result != types.ty(locals[0].ty.get())? {
        return Err(INVALID.into());
    }
    if result == Ty::Map {
        let [live, make, ret] = body.body.statements.as_slice() else {
            return Err(INVALID.into());
        };
        let S::Call(call) = &make.kind else {
            return Err(INVALID.into());
        };
        if arity != 0
            || locals.len() != 1
            || !matches!(live.kind, S::StorageLive(0))
            || !matches!(ret.kind, S::Return)
            || !matches!(call.dest.kind, PlaceKind::Local(0))
            || types.ty(call.dest.ty.get())? != Ty::Map
            || !call.call.args.is_empty()
            || types.method(call, regions)? != Method::New
        {
            return Err(INVALID.into());
        }
        return Entry::fresh(name, width);
    }
    let mut receiver = None;
    let mut parameters = vec![];
    let mut state = State::default();
    for (i, input) in sig.inputs.iter().enumerate() {
        let slot = i + 1;
        let ty = types.ty(input.get())?;
        if ty != types.ty(locals[slot].ty.get())? {
            return Err(INVALID.into());
        }
        let value = match ty {
            Ty::Map => return Err("public map parameters must be borrowed".into()),
            Ty::Borrow(write) => {
                if receiver.replace((i, write)).is_some() {
                    return Err("only one borrowed opaque map is allowed".into());
                }
                None
            }
            Ty::Text | Ty::Word | Ty::Flag => {
                parameters.push(ty.core()?);
                Some(ValueId(i))
            }
            _ => return Err(INVALID.into()),
        };
        state.live.insert(slot);
        state.values.insert(slot, value);
    }
    let (position, mutable) = receiver.ok_or(INVALID)?;
    let mut lower = Lower {
        types,
        locals,
        regions,
        receiver: position + 1,
        next: 0,
        blocks: vec![],
    };
    let statements = body.body.statements.iter().collect::<Vec<_>>();
    lower.branch(state, &statements)?;
    let function = c::Function {
        parameters,
        result: result.core()?,
        blocks: lower.blocks,
    };
    Entry::borrowed(name, width, function, position, mutable)
}
