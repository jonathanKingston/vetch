//! Path-sensitive lowering. A branch receives fresh block parameters for
//! every live binding. Only the selected edge can introduce an arm binding.
//! A return or trap terminates its own path before the enclosing suffix.
use super::*;
use backend_js::payloads::live::{Observation, borrowed};
use c::{BlockId, Edge, Terminator as End};
use l::{Operand as Arg, PlaceKind as P, Projection as Proj, Rvalue as R, StatementKind as S};
use scalar_core::switch_plan::{self, SwitchPlan};

#[derive(Clone, Copy)]
struct ValueRef {
    id: Id,
    ty: Ty,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Local(usize),
    Deref,
    Arm(usize),
    Field(usize),
}
type Path = Vec<Step>;
#[derive(Clone, Default)]
struct State {
    live: BTreeSet<usize>,
    values: BTreeMap<Path, ValueRef>,
    // A selected arm authorizes a field of a source place. It does
    // not capture the object that a later evaluation will observe.
    selected: BTreeMap<Path, usize>,
    moved: Vec<Path>,
    // Only shared, nonescaping, immutable loans are admitted. A reborrow
    // retains its immediate lender until it is consumed or retired.
    loans: BTreeMap<usize, usize>,
}
fn root(id: usize) -> Path {
    vec![Step::Local(id)]
}

struct Block {
    index: BlockId,
    env: State,
}
struct Builder<'a, 's> {
    ctx: &'a mut Context<'s>,
    views: Option<&'a mut live::Plan>,
    wire: BTreeSet<Id>,
    mark_result_reads: bool,
    arg_count: usize,
    locals: Vec<Ty>,
    regions: u64,
    panic: scalar_core::literal_panic::Plan,
    blocks: Vec<c::Block>,
    next: usize,
}

pub(super) fn lower(
    ctx: &mut Context,
    decl: &l::Declaration,
    views: Option<&mut live::Plan>,
) -> Result<c::Function> {
    lower_using(ctx, decl, views, false)
}

pub(super) fn lower_observed_result(
    ctx: &mut Context,
    decl: &l::Declaration,
) -> Result<c::Function> {
    ctx.text_receiver = result_inputs::text_receiver::identify(ctx, decl)?;
    let result = lower_using(ctx, decl, None, true);
    ctx.text_receiver = None;
    result
}

fn lower_using(
    ctx: &mut Context,
    decl: &l::Declaration,
    views: Option<&mut live::Plan>,
    mark_result_reads: bool,
) -> Result<c::Function> {
    let (params, result) = ctx.signature(decl)?;
    let body: l::StructuredBody = serde_json::from_value(decl.body["Structured"].clone())
        .map_err(|e| format!("structured body: {e}"))?;
    let regions = decl.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or("missing body regions")?;
    let raw = &decl.body["Structured"]["locals"]["locals"];
    if body.locals.arg_count != params.len()
        || body.locals.locals.len() <= params.len()
        || body.locals.locals.len() > 256
    {
        return Err("payload local count".into());
    }
    admission::check(ctx.source, &decl.body["Structured"]["body"], raw)?;
    let records = scalar_core::RecordContext {
        promoted_globals: ctx
            .source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|g| (g.def_id, g))
            .collect(),
        ..Default::default()
    };
    let declarations = ctx
        .source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    let panic = scalar_core::literal_panic::Plan::build(
        &body,
        ctx.source,
        &decl.body,
        &declarations,
        &records,
    )?;
    let mut locals = vec![];
    for (i, v) in body.locals.locals.iter().enumerate() {
        if v.index != i
            || raw[i]["borrowck_constraints"] != json!([])
            || raw[i].get("drop_flag_for") != Some(&Value::Null)
        {
            return Err("invalid payload local or cleanup flag".into());
        }
        if let l::Type::Ref(r, _, _) = v.ty.get()
            && !body_region(r, regions)
        {
            return Err("invalid shared body region".into());
        }
        if panic.erased_local(i) || scalar_core::promoted_str::shared_ref(v.ty.get()) {
            locals.push(Ty::PanicTemporary);
        } else {
            locals.push(ctx.ty(v.ty.get())?);
        }
    }
    if locals[0] != result || locals[1..=params.len()] != params {
        return Err("payload body signature mismatch".into());
    }
    let mut b = Builder {
        ctx,
        views,
        wire: BTreeSet::new(),
        mark_result_reads,
        arg_count: params.len(),
        locals,
        regions,
        panic,
        blocks: vec![],
        next: 0,
    };
    let mut entry = b.block()?;
    for (i, ty) in params.iter().enumerate() {
        entry.env.live.insert(i + 1);
        let parameter = if b.views.is_some() {
            borrowed(ty.core())
        } else {
            ty.core()
        };
        let id = b.parameter(&entry, parameter);
        if matches!(parameter, Type::WireRecord(_)) {
            b.wire.insert(id);
        }
        entry
            .env
            .values
            .insert(root(i + 1), ValueRef { id, ty: *ty });
    }
    let steps = match &b.ctx.text_receiver {
        Some(receiver) => receiver.steps(&body)?,
        None => body.body.statements.iter().collect(),
    };
    let mut todo = vec![(entry, steps)];
    while let Some((block, steps)) = todo.pop() {
        b.run(block, &steps, &mut todo)?;
    }
    Ok(c::Function {
        parameters: b.blocks[0].parameters.iter().map(|(_, ty)| *ty).collect(),
        result: result.core(),
        blocks: b.blocks,
    })
}

fn body_region(v: &Value, limit: u64) -> bool {
    v["Body"]
        .as_u64()
        .is_some_and(|n| n < limit && *v == json!({"Body":n}))
}

impl Builder<'_, '_> {
    fn block(&mut self) -> Result<Block> {
        if self.blocks.len() >= 512 || self.next > 32768 {
            return Err("payload control flow budget".into());
        }
        let index = BlockId(self.blocks.len());
        self.blocks.push(c::Block {
            parameters: vec![],
            instructions: vec![],
            terminator: End::Trap(c::Trap::Explicit),
        });
        Ok(Block {
            index,
            env: State::default(),
        })
    }
    fn fresh(&mut self) -> Id {
        let id = Id(self.next);
        self.next += 1;
        id
    }
    fn parameter(&mut self, b: &Block, ty: Type) -> Id {
        let id = self.fresh();
        self.blocks[b.index.0].parameters.push((id, ty));
        id
    }
    fn push(&mut self, b: &Block, operation: Op) -> Id {
        let result = self.fresh();
        self.blocks[b.index.0]
            .instructions
            .push(c::Instruction { result, operation });
        result
    }
    fn edge(&mut self, b: &Block, payload: Option<(Path, Ty)>) -> Result<(Edge, Block)> {
        let mut dst = self.block()?;
        dst.env = b.env.clone();
        let mut arguments = vec![];
        let binding = payload.map(|(p, ty)| {
            (
                p,
                ValueRef {
                    id: self.parameter(&dst, ty.core()),
                    ty,
                },
            )
        });
        for v in dst.env.values.values_mut() {
            arguments.push(v.id);
            let id = self.fresh();
            let ty = if self.wire.contains(&v.id) {
                self.wire.insert(id);
                borrowed(v.ty.core())
            } else {
                v.ty.core()
            };
            self.blocks[dst.index.0].parameters.push((id, ty));
            v.id = id;
        }
        if let Some((p, v)) = binding {
            dst.env.values.insert(p, v);
        }
        Ok((
            Edge {
                target: dst.index,
                arguments,
            },
            dst,
        ))
    }

    fn observe(&mut self, b: &Block, op: Observation, args: Vec<Id>, ty: Type) -> Result<ValueRef> {
        let operation = self
            .views
            .as_deref_mut()
            .ok_or("missing payload view")?
            .operation(op, args);
        let id = self.push(b, operation);
        if matches!(ty, Type::Record(_)) {
            self.wire.insert(id);
        }
        Ok(ValueRef {
            id,
            ty: Ty::Owned(ty),
        })
    }

    fn read(&mut self, b: &Block, place: &l::Place) -> Result<(Path, ValueRef)> {
        let (path, value) = match &place.kind {
            P::Local(id) => {
                let p = root(*id);
                let v = *b
                    .env
                    .values
                    .get(&p)
                    .ok_or("dead or uninitialized payload local")?;
                (p, v)
            }
            P::Projection(base, proj) => {
                let (mut p, mut v) = self.read(b, base)?;
                match proj {
                    Proj::Deref => {
                        let Ty::Shared(t) = v.ty else {
                            return Err("invalid payload dereference".into());
                        };
                        p.push(Step::Deref);
                        v.ty = Ty::Owned(t);
                    }
                    Proj::Field(Some(k), 0)
                        if matches!(v.ty, Ty::Owned(Type::Result(_)) | Ty::Flow(_)) =>
                    {
                        p.push(Step::Arm(*k));
                        v = *b
                            .env
                            .values
                            .get(&p)
                            .ok_or("Result projection outside selected arm")?;
                        // Only the direct public receiver gets a marker.
                        // Binding once and reusing a local must read once.
                        if self.mark_result_reads
                            && matches!(p.as_slice(), [Step::Local(1), Step::Arm(_)])
                        {
                            v.id = self.push(b, Op::Copy(v.id));
                        }
                    }
                    Proj::Field(variant, i) if self.wire.contains(&v.id) => {
                        let Type::Record(parent) = v.ty.owned()? else {
                            return Err("missing live payload layout".into());
                        };
                        let layout = match (self.ctx.sums.get(&parent), variant) {
                            (None, None) => parent,
                            (Some(Sum::Tagged), Some(k)) if b.env.selected.get(&p) == Some(k) => {
                                p.push(Step::Arm(*k));
                                let Some(Type::Option(c::OptionPayload::Record(payload))) =
                                    self.ctx.records[parent.0].fields.get(*k).map(|f| f.ty)
                                else {
                                    return Err("missing live payload variant".into());
                                };
                                payload
                            }
                            _ => return Err("live payload projection outside selected arm".into()),
                        };
                        let ty = self.ctx.records[layout.0]
                            .fields
                            .get(*i)
                            .ok_or("unknown live payload field")?
                            .ty;
                        let op = Observation::Field {
                            parent,
                            variant: *variant,
                            index: *i,
                        };
                        v = self.observe(b, op, vec![v.id], ty)?;
                        p.push(Step::Field(*i));
                    }
                    Proj::Field(variant, i) => {
                        let Type::Record(id) = v.ty.owned()? else {
                            return Err("expected product for payload field".into());
                        };
                        match (self.ctx.sums.get(&id), variant) {
                            (Some(Sum::Tagged), Some(k)) => {
                                p.push(Step::Arm(*k));
                                v = *b
                                    .env
                                    .values
                                    .get(&p)
                                    .ok_or("payload projection outside selected arm")?;
                            }
                            (None, None) => {}
                            _ => return Err("mismatched payload field variant".into()),
                        }
                        let Type::Record(id) = v.ty.owned()? else {
                            return Err("missing arm record".into());
                        };
                        let ty = self.ctx.records[id.0]
                            .fields
                            .get(*i)
                            .ok_or("unknown payload field")?
                            .ty;
                        v = ValueRef {
                            id: self.push(
                                b,
                                Op::RecordField {
                                    record: v.id,
                                    field: *i,
                                },
                            ),
                            ty: Ty::Owned(ty),
                        };
                        p.push(Step::Field(*i));
                    }
                    _ => return Err("unsupported payload projection".into()),
                }
                (p, v)
            }
            _ => return Err("payload requires local places".into()),
        };
        if value.ty != self.ctx.ty(place.ty.get())? {
            return Err("mismatched payload place type".into());
        }
        if b.env.moved.iter().any(|old| path.starts_with(old)) {
            return Err("use after payload move".into());
        }
        Ok((path, value))
    }

    fn operand(&mut self, b: &mut Block, arg: &Arg) -> Result<ValueRef> {
        if let Arg::Const(c) = arg {
            let c = c.get();
            let value = match &c.kind {
                l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, n))
                    if width == "U32" =>
                {
                    let word = n.parse::<u32>().map_err(|_| "invalid u32 literal")?;
                    if *n != word.to_string() {
                        return Err("noncanonical u32 literal".into());
                    }
                    word_value(word)
                }
                l::ConstantKind::Integer(l::IntegerConstant::Signed(..))
                    if self.ctx.products || self.ctx.numeric_results =>
                {
                    c::Value::I32(scalar_core::numeric::signed(c)?)
                }
                l::ConstantKind::Bool(x) => c::Value::Bool(*x),
                _ => return Err("unsupported payload literal".into()),
            };
            let ty = Ty::Owned(value.ty());
            if self.ctx.ty(c.ty.get())? != ty {
                return Err("mistyped payload literal".into());
            }
            return Ok(ValueRef {
                id: self.push(b, Op::Literal(value)),
                ty,
            });
        }
        let (Arg::Copy(p, _) | Arg::Move(p)) = arg else {
            unreachable!()
        };
        let (path, v) = self.read(b, p)?;
        if b.env.moved.iter().any(|old| old.starts_with(&path)) {
            return Err("use after partial payload move".into());
        }
        if matches!(arg, Arg::Move(_)) {
            if path.contains(&Step::Deref) {
                return Err("move through shared payload".into());
            }
            let Step::Local(i) = path[0] else {
                unreachable!()
            };
            if b.env.loans.values().any(|x| *x == i) {
                return Err("move of borrowed payload".into());
            }
            b.env.loans.remove(&i);
            b.env.moved.push(path);
        } else if !matches!(
            v.ty,
            Ty::Owned(WORD | Type::Bool | Type::I32 | Type::F64 | Type::Unit)
                | Ty::Residual(WORD | Type::Bool)
        ) {
            return Err("copy of non-Copy payload".into());
        }
        Ok(v)
    }

    fn aggregate(
        &mut self,
        b: &mut Block,
        a: &l::Adt,
        k: Option<usize>,
        args: &[Arg],
    ) -> Result<ValueRef> {
        let ty = self.ctx.adt(a, 0)?;
        if let Type::Enum(layout) = ty {
            if !args.is_empty() {
                return Err("unexpected numeric enum payload".into());
            }
            let discriminant = self
                .ctx
                .enums
                .constructor_tag(a, k.ok_or("missing numeric tag")?)?;
            return Ok(ValueRef {
                id: self.push(
                    b,
                    Op::EnumConstruct {
                        layout,
                        discriminant,
                    },
                ),
                ty: Ty::Owned(ty),
            });
        }
        if let Type::Result(layout) = ty {
            let [arg] = args else {
                return Err("Result constructor requires one field".into());
            };
            let arm = match k {
                Some(0) => c::ResultArm::Ok,
                Some(1) => c::ResultArm::Err,
                _ => return Err("invalid Result tag".into()),
            };
            let v = self.operand(b, arg)?;
            let payload = match v.ty.owned()? {
                Type::Result(inner) => {
                    let (function, record) = self.ctx.packed(inner)?;
                    if layout.payload(arm) != Type::Record(record) {
                        return Err("mismatched nested Result".into());
                    }
                    self.push(
                        b,
                        Op::Call {
                            function,
                            arguments: vec![v.id],
                        },
                    )
                }
                t if t == layout.payload(arm) => v.id,
                _ => return Err("Result payload type mismatch".into()),
            };
            return Ok(ValueRef {
                id: self.push(
                    b,
                    Op::Result {
                        layout,
                        arm,
                        payload,
                    },
                ),
                ty: Ty::Owned(ty),
            });
        }
        if ty == Type::Unit && k.is_none() && args.is_empty() {
            return Ok(ValueRef {
                id: self.push(b, Op::Literal(c::Value::Unit)),
                ty: Ty::Owned(ty),
            });
        }
        let Type::Record(record) = ty else {
            return Err("expected record aggregate".into());
        };
        let layout = &self.ctx.records[record.0];
        let payload = match (self.ctx.sums.get(&record), k) {
            (Some(Sum::Tagged), Some(k)) => match layout.fields.get(k).map(|f| f.ty) {
                Some(Type::Option(c::OptionPayload::Record(id))) => id,
                _ => return Err("unknown payload constructor tag".into()),
            },
            (None, None) => record,
            _ => return Err("missing or unexpected payload tag".into()),
        };
        if self.ctx.records[payload.0].fields.len() != args.len() {
            return Err("payload field arity".into());
        }
        let mut fields = vec![];
        for (i, arg) in args.iter().enumerate() {
            let v = self.operand(b, arg)?;
            if v.ty.owned()? != self.ctx.records[payload.0].fields[i].ty {
                return Err("payload field type mismatch".into());
            }
            fields.push(v.id);
        }
        if fields.iter().any(|v| self.wire.contains(v)) {
            if k.is_some() || !self.ctx.tuples.contains(&record) {
                return Err("live payload cannot escape into an owned aggregate".into());
            }
            return self.observe(b, Observation::Group(record), fields, ty);
        }
        let mut id = self.push(
            b,
            Op::Record {
                record: payload,
                fields,
            },
        );
        if let Some(k) = k {
            let mut fields = vec![];
            for i in 0..self.ctx.records[record.0].fields.len() {
                let Type::Option(slot) = self.ctx.records[record.0].fields[i].ty else {
                    unreachable!()
                };
                fields.push(self.push(
                    b,
                    if i == k {
                        Op::OptionSome(id)
                    } else {
                        Op::OptionNone(slot)
                    },
                ));
            }
            id = self.push(b, Op::Record { record, fields });
        }
        Ok(ValueRef {
            id,
            ty: Ty::Owned(ty),
        })
    }

    fn eval(&mut self, b: &mut Block, r: &R) -> Result<ValueRef> {
        match r {
            R::Aggregate(l::Aggregate::Adt(a, k, None), args) => self.aggregate(b, a, *k, args),
            R::Use(arg, mode) if *mode == "Yes" => self.operand(b, arg),
            R::Ref(borrow) if matches!(borrow.kind, l::BorrowKind::Shared) => {
                let ty = &borrow.ptr_metadata["Const"]["Untagged"]["ty"];
                if !scalar_core::vectors::external_remove::canonical_unit(self.ctx.source, ty)
                    || borrow.ptr_metadata
                        != json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":ty}}})
                {
                    return Err("invalid shared payload metadata".into());
                }
                let (path, v) = self.read(b, &borrow.place)?;
                if b.env.moved.iter().any(|p| p.starts_with(&path)) {
                    return Err("borrow of moved payload".into());
                }
                Ok(ValueRef {
                    id: v.id,
                    ty: Ty::Shared(v.ty.owned()?),
                })
            }
            R::UnaryOp(l::UnaryOp::Not, x) if self.ctx.products => {
                let arg = self.operand(b, x)?;
                if arg.ty != Ty::Owned(Type::Bool) {
                    return Err("expected a Boolean product operand".into());
                }
                Ok(ValueRef {
                    id: self.push(b, Op::Not(arg.id)),
                    ty: arg.ty,
                })
            }
            R::UnaryOp(l::UnaryOp::Cast(target), x) if self.ctx.products => {
                let arg = self.operand(b, x)?;
                let target = self.ctx.value(target, 0)?;
                if arg.ty != Ty::Owned(Type::I32) || target != Type::F64 {
                    return Err("expected an exact signed product widening".into());
                }
                Ok(ValueRef {
                    id: self.push(
                        b,
                        Op::Numeric(c::Numeric::Cast {
                            value: arg.id,
                            target,
                        }),
                    ),
                    ty: Ty::Owned(target),
                })
            }
            R::BinaryOp(op, x, y) => {
                use l::BinaryOp::*;
                let left = self.operand(b, x)?;
                let right = self.operand(b, y)?;
                if self.ctx.products
                    && matches!(left.ty, Ty::Owned(Type::I32 | Type::F64))
                    && right.ty == left.ty
                {
                    let kind = scalar_core::numeric::binary(op, x, y)
                        .ok_or("unsupported numeric product operation")?;
                    return Ok(ValueRef {
                        id: self.push(b, Op::Numeric(kind.operation(left.id, right.id))),
                        ty: left.ty,
                    });
                }
                if left.ty != Ty::Owned(WORD) || right.ty != left.ty {
                    return Err("payload requires u32 operands".into());
                }
                let (left, right) = (left.id, right.id);
                let (ty, operation) = match op {
                    Add(l::Overflow::Panic) | Sub(l::Overflow::Panic) => (
                        WORD,
                        Op::Binary {
                            ty: c::UInt::U32,
                            op: if matches!(op, Add(_)) {
                                c::Arithmetic::Add
                            } else {
                                c::Arithmetic::Sub
                            },
                            overflow: c::Overflow::Checked,
                            left,
                            right,
                        },
                    ),
                    _ => {
                        let op = match op {
                            Eq => c::Comparison::Equal,
                            Lt => c::Comparison::Less,
                            Gt => c::Comparison::Greater,
                            _ => return Err("unsupported payload scalar operation".into()),
                        };
                        (
                            Type::Bool,
                            Op::Compare {
                                ty: WORD,
                                op,
                                left,
                                right,
                            },
                        )
                    }
                };
                Ok(ValueRef {
                    id: self.push(b, operation),
                    ty: Ty::Owned(ty),
                })
            }
            _ => Err("unsupported payload assignment".into()),
        }
    }
    fn write(&mut self, b: &mut Block, p: &l::Place, v: ValueRef) -> Result<()> {
        // Rebuild an initialized local product from its current private value.
        // Keep argument identities, aliases, sums and partially moved records
        // out of the update path. Scalar fields cannot hide a loan or move.
        if let P::Projection(base, Proj::Field(None, field)) = &p.kind
            && let P::Local(i) = base.kind
            && i > self.arg_count
        {
            let (path, current) = self.read(b, base)?;
            let Ty::Owned(Type::Record(layout)) = current.ty else {
                return Err("payload field update requires a local record".into());
            };
            let fields = &self.ctx.records[layout.0].fields;
            if !b.env.live.contains(&i)
                || self.wire.contains(&current.id)
                || b.env.loans.values().any(|owner| *owner == i)
                || b.env.moved.iter().any(|moved| moved.starts_with(&path))
                || self.ctx.sums.contains_key(&layout)
                || !fields
                    .iter()
                    .all(|f| matches!(f.ty, WORD | Type::Bool | Type::I32 | Type::F64))
            {
                return Err(
                    "payload field update requires an unborrowed private scalar record".into(),
                );
            }
            if fields.get(*field).map(|f| Ty::Owned(f.ty)) != Some(v.ty)
                || self.ctx.ty(p.ty.get())? != v.ty
            {
                return Err("payload field update index or type mismatch".into());
            }
            let id = self.push(
                b,
                Op::RecordUpdate {
                    record: current.id,
                    field: *field,
                    value: v.id,
                },
            );
            b.env.values.insert(path, ValueRef { id, ..current });
            return Ok(());
        }
        let P::Local(i) = p.kind else {
            return Err("payload requires local destination".into());
        };
        if !b.env.live.contains(&i)
            || self.locals.get(i) != Some(&v.ty)
            || self.ctx.ty(p.ty.get())? != v.ty
            || b.env.values.insert(root(i), v).is_some()
        {
            return Err("payload destination type, lifetime or reassignment mismatch".into());
        }
        Ok(())
    }
    fn call(&mut self, b: &mut Block, call: &l::CallStatement) -> Result<()> {
        let Some((last, cleanup)) = call.on_unwind.statements.split_last() else {
            return Err("missing payload unwind".into());
        };
        let mut dead = BTreeSet::new();
        if !matches!(last.kind,S::UnwindResume) || cleanup.iter().any(|s|
            !matches!(s.kind,S::StorageDead(i) if i!=0 && b.env.live.contains(&i) && dead.insert(i))){
            return Err("payload refuses observable or malformed unwind".into());
        }
        let l::Function::Regular(f) = &call.call.func;
        let l::FunctionKind::Fun(id) = f.kind;
        let d = self.ctx.function(id)?;
        if !d.item_meta.is_local {
            if call.call.safety != "Inherit" {
                return Err("unsafe Try call".into());
            }
            let [arg] = call.call.args.as_slice() else {
                return Err("Try call requires one operand".into());
            };
            let value = self.operand(b, arg)?;
            let result = match self.ctx.intrinsic(d, f)? {
                conversion::Intrinsic::Branch(layout)
                    if value.ty == Ty::Owned(Type::Result(layout)) =>
                {
                    ValueRef {
                        id: value.id,
                        ty: Ty::Flow(layout),
                    }
                }
                conversion::Intrinsic::Residual {
                    source,
                    result,
                    convert,
                } if value.ty == Ty::Residual(source) => {
                    let payload = if let Some(function) = convert {
                        self.push(
                            b,
                            Op::Call {
                                function,
                                arguments: vec![value.id],
                            },
                        )
                    } else {
                        value.id
                    };
                    let id = self.push(
                        b,
                        Op::Result {
                            layout: result,
                            arm: c::ResultArm::Err,
                            payload,
                        },
                    );
                    ValueRef {
                        id,
                        ty: Ty::Owned(Type::Result(result)),
                    }
                }
                _ => return Err("mismatched Try operand".into()),
            };
            return self.write(b, &call.dest, result);
        }
        let (inputs, result) = self.ctx.signature(d)?;
        let regions = f.generics.get("regions").ok_or("missing call regions")?;
        if call.call.safety != "Inherit"
            || regions.len() != d.generics["regions"].len()
            || !regions.iter().all(|v| body_region(v, self.regions))
            || serde_json::to_value(&f.generics).ok()
                != Some(json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]}))
            || inputs.len() != call.call.args.len()
        {
            return Err("invalid payload call arguments".into());
        }
        let mut arguments = vec![];
        for (arg, &ty) in call.call.args.iter().zip(&inputs) {
            let v = self.operand(b, arg)?;
            if v.ty != ty {
                return Err("payload call type mismatch".into());
            }
            arguments.push(v.id);
        }
        let mut function = self.ctx.register(id)?;
        if arguments.iter().any(|v| self.wire.contains(v)) {
            // First evaluate every argument. A call to a selected public
            // entry then repeats its own structural guards in parameter
            // order, even when its caller has already guarded the object.
            if self.views.as_ref().is_some_and(|p| p.exported(function)) {
                for (arg, ty) in arguments.iter_mut().zip(inputs) {
                    if let Type::Record(id) = ty.core() {
                        *arg = self
                            .observe(b, Observation::Recheck(id), vec![*arg], ty.core())?
                            .id;
                    }
                }
            }
            function = self
                .views
                .as_deref_mut()
                .ok_or("missing live payload call")?
                .register(function)?;
        }
        let id = self.push(
            b,
            Op::Call {
                function,
                arguments,
            },
        );
        self.write(b, &call.dest, ValueRef { id, ty: result })
    }

    fn run<'a>(
        &mut self,
        mut b: Block,
        steps: &[&'a l::Statement],
        todo: &mut Vec<(Block, Vec<&'a l::Statement>)>,
    ) -> Result<()> {
        for (pos, s) in steps.iter().enumerate() {
            match &s.kind {
                S::StorageLive(i) if *i < self.locals.len() && b.env.live.insert(*i) => {}
                // Normal return can retire the two uninitialized, witnessed
                // formatting temporaries of the sibling panic path.
                S::StorageDead(i)
                    if *i != 0
                        && (b.env.live.remove(i)
                            || self.locals.get(*i) == Some(&Ty::PanicTemporary)) =>
                {
                    if b.env.loans.values().any(|x| x == i) {
                        return Err("shared payload outlives its owner".into());
                    }
                    b.env.loans.remove(i);
                    let local = root(*i);
                    b.env.values.retain(|p, _| !p.starts_with(&local));
                    b.env.selected.retain(|p, _| !p.starts_with(&local));
                    b.env.moved.retain(|p| !p.starts_with(&local));
                }
                S::Borrowck(l::Borrowck::FakeRead(p)) => {
                    let start = self.blocks[b.index.0].instructions.len();
                    self.read(&b, p)?;
                    // A borrow-check witness validates the place but performs
                    // no source read. Preserve the original owned lowering.
                    if self.views.is_some() {
                        self.blocks[b.index.0].instructions.truncate(start);
                    }
                }
                S::PlaceMention(_) => {}
                S::Assign(p, R::Ref(borrow))
                    if scalar_core::promoted_str::is_str(borrow.place.ty.get()) =>
                {
                    // Only the exact adjacent literal formatting pair can consume this.
                    let P::Local(i) = p.kind else {
                        return Err("bad panic temporary".into());
                    };
                    if self.locals.get(i) != Some(&Ty::PanicTemporary)
                        || !matches!(steps.get(pos+1).map(|s|&s.kind),Some(S::Call(c)) if self.panic.constructor(c))
                    {
                        return Err("unwitnessed panic literal".into());
                    }
                }
                S::Call(call) if self.panic.constructor(call) => {}
                S::Panic(panic) if self.panic.panic(panic) => {
                    self.blocks[b.index.0].terminator = End::Trap(c::Trap::Explicit);
                    return Ok(());
                }
                S::Assign(p, r) => {
                    let value = self.eval(&mut b, r)?;
                    self.write(&mut b, p, value)?;
                    if let Ty::Shared(_) = value.ty {
                        let (P::Local(target), R::Ref(borrow)) = (&p.kind, r) else {
                            return Err("shared payload escape".into());
                        };
                        let mut base = &borrow.place;
                        while let P::Projection(next, _) = &base.kind {
                            base = next;
                        }
                        let P::Local(owner) = base.kind else {
                            return Err("nonlocal payload loan".into());
                        };
                        b.env.loans.insert(*target, owner);
                    }
                }
                S::Call(call) => self.call(&mut b, call)?,
                S::Switch(sw) => {
                    let branches = self.switch(&mut b, sw)?;
                    for (index, child) in branches {
                        let next = sw.branches[index]
                            .statements
                            .iter()
                            .chain(steps[pos + 1..].iter().copied())
                            .collect();
                        todo.push((child, next));
                    }
                    return Ok(());
                }
                S::Return => {
                    let v = b
                        .env
                        .values
                        .get(&root(0))
                        .ok_or("missing payload return value")?;
                    if b.env.moved.iter().any(|p| p.starts_with(&root(0))) {
                        return Err("moved payload return".into());
                    }
                    if self.wire.contains(&v.id) {
                        return Err("live payload identity cannot escape".into());
                    }
                    self.blocks[b.index.0].terminator = End::Return(v.id);
                    return Ok(());
                }
                _ => return Err("unsupported payload effect, lifetime or cleanup".into()),
            }
        }
        Err("missing return on payload path".into())
    }

    fn switch(&mut self, b: &mut Block, sw: &l::Switch) -> Result<Vec<(usize, Block)>> {
        let mut selected = vec![];
        match &sw.data.scrutinee {
            l::Scrutinee::Value(arg) => {
                let v = self.operand(b, arg)?;
                match switch_plan::validate(sw, v.ty.owned()?)? {
                    SwitchPlan::Bool([f, t]) => {
                        let (yes, y) = self.edge(b, None)?;
                        let (no, n) = self.edge(b, None)?;
                        self.blocks[b.index.0].terminator = End::Branch {
                            condition: v.id,
                            yes,
                            no,
                        };
                        selected.extend([(t, y), (f, n)]);
                    }
                    SwitchPlan::Integer {
                        ty: WORD,
                        cases,
                        fallback,
                    } => return self.cases(b, v, cases, fallback),
                    SwitchPlan::Integer { .. } => {
                        return Err("payload switch requires a u32 subject".into());
                    }
                }
            }
            l::Scrutinee::Discriminant(p) => {
                let (path, v) = self.read(b, p)?;
                if b.env.moved.iter().any(|old| old.starts_with(&path)) {
                    return Err("match after partial payload move".into());
                }
                // Re-matching replaces any earlier downcast of the same
                // place, including nested bindings of that downcast.
                b.env
                    .values
                    .retain(|key, _| key.len() <= path.len() || !key.starts_with(&path));
                if !matches!(v.ty, Ty::Owned(_) | Ty::Flow(_)) {
                    return Err("invalid discriminant subject".into());
                }
                if let Type::Enum(_) = v.ty.core() {
                    let Some(SwitchPlan::Integer {
                        ty: WORD,
                        cases,
                        fallback,
                    }) = switch_plan::fieldless(sw, &self.ctx.enums)?
                    else {
                        return Err("invalid numeric enum switch".into());
                    };
                    let id = self.push(b, Op::EnumDiscriminant(v.id));
                    return self.cases(
                        b,
                        ValueRef {
                            id,
                            ty: Ty::Owned(WORD),
                        },
                        cases,
                        fallback,
                    );
                }
                if let Type::Result(layout) = v.ty.core() {
                    let arms = arms(sw, p, 2)?;
                    let mut success = path.clone();
                    success.push(Step::Arm(0));
                    let mut failure = path;
                    failure.push(Step::Arm(1));
                    let (ok, y) = self.edge(
                        b,
                        Some((success, Ty::Owned(layout.payload(c::ResultArm::Ok)))),
                    )?;
                    let error = layout.payload(c::ResultArm::Err);
                    let ty = match v.ty {
                        Ty::Flow(_) => Ty::Residual(error),
                        Ty::Owned(_) => Ty::Owned(error),
                        _ => return Err("invalid Result subject".into()),
                    };
                    let (err, n) = self.edge(b, Some((failure, ty)))?;
                    self.blocks[b.index.0].terminator = End::MatchResult {
                        result: v.id,
                        ok,
                        err,
                    };
                    return Ok(vec![(arms[0], y), (arms[1], n)]);
                }
                let Type::Record(record) = v.ty.owned()? else {
                    return Err("expected payload enum".into());
                };
                if self.ctx.sums.get(&record) != Some(&Sum::Tagged) {
                    return Err("match on product".into());
                }
                let n = self.ctx.records[record.0].fields.len();
                let arms = arms(sw, p, n)?;
                if self.wire.contains(&v.id) {
                    // Evaluate the scrutinee once. All comparisons inspect
                    // the same checked ordinal, including a wildcard arm.
                    b.env.selected.retain(|key, _| !key.starts_with(&path));
                    let tag = self.observe(b, Observation::Tag(record), vec![v.id], WORD)?;
                    let cases = (0..n).map(|k| (word_value(k as u32), k)).collect();
                    for (k, mut child) in self.cases(b, tag, cases, n)? {
                        if k == n {
                            // The JS observer rejects unknown tags. A reference
                            // host returning an out-of-domain ordinal must not
                            // select a valid arm, including a wildcard.
                            self.blocks[child.index.0].terminator = End::Trap(c::Trap::Explicit);
                            continue;
                        }
                        child.env.selected.insert(path.clone(), k);
                        selected.push((arms[k], child));
                    }
                    return Ok(selected);
                }
                for (k, arm) in arms.into_iter().enumerate() {
                    let Type::Option(payload) = self.ctx.records[record.0].fields[k].ty else {
                        unreachable!()
                    };
                    let (_, subject) = self.read(b, p)?;
                    let option = self.push(
                        b,
                        Op::RecordField {
                            record: subject.id,
                            field: k,
                        },
                    );
                    let mut key = path.clone();
                    key.push(Step::Arm(k));
                    let (some, child) = self.edge(b, Some((key, Ty::Owned(payload.ty()))))?;
                    let (none, next) = self.edge(b, None)?;
                    self.blocks[b.index.0].terminator =
                        End::MatchOptionalRecord { option, some, none };
                    selected.push((arm, child));
                    *b = next;
                }
                // The impossible all-None representation never becomes a
                // source fallback, even for a wildcard arm.
                self.blocks[b.index.0].terminator = End::Trap(c::Trap::Explicit);
            }
        }
        Ok(selected)
    }

    fn cases(
        &mut self,
        b: &mut Block,
        v: ValueRef,
        cases: Vec<(c::Value, usize)>,
        fallback: usize,
    ) -> Result<Vec<(usize, Block)>> {
        let mut selected = vec![];
        let mut subject = v.id;
        for (tag, arm) in cases {
            if tag.ty() != WORD {
                return Err("payload switch requires a u32 tag".into());
            }
            let right = self.push(b, Op::Literal(tag));
            let condition = self.push(
                b,
                Op::Compare {
                    ty: WORD,
                    op: c::Comparison::Equal,
                    left: subject,
                    right,
                },
            );
            let (yes, child) = self.edge(b, None)?;
            selected.push((arm, child));
            let (mut no, next) = self.edge(b, None)?;
            no.arguments.push(subject);
            subject = self.parameter(&next, WORD);
            self.blocks[b.index.0].terminator = End::Branch { condition, yes, no };
            *b = next;
        }
        let (edge, child) = self.edge(b, None)?;
        self.blocks[b.index.0].terminator = End::Jump(edge);
        selected.push((fallback, child));
        Ok(selected)
    }
}

fn word_value(n: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: n.into(),
    }
}

fn arms(sw: &l::Switch, subject: &l::Place, n: usize) -> Result<Vec<usize>> {
    let l::Type::Adt(a) = subject.ty.get() else {
        return Err("missing nominal match subject".into());
    };
    let mut arms = vec![None; n];
    for (c, arm) in &sw.data.branches {
        let k = c.get();
        let l::ConstantKind::Discriminant(nominal, tag) = &k.kind else {
            return Err("expected payload discriminant".into());
        };
        if nominal != a
            || *tag >= n
            || arms[*tag].replace(*arm).is_some()
            || !matches!(k.ty.get(),l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(w))) if w=="Isize")
        {
            return Err("wrong, duplicate or mistyped payload discriminant".into());
        }
    }
    if arms.contains(&None) != sw.data.fallback.is_some() {
        return Err("non-exhaustive or redundant payload fallback".into());
    }
    let targets: Vec<_> = arms
        .into_iter()
        .map(|a| a.or(sw.data.fallback).unwrap())
        .collect();
    if targets
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .ne(0..sw.branches.len())
    {
        return Err("unknown or unselected payload branch".into());
    }
    Ok(targets)
}
