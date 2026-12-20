//! Straight-line scalar field updates. Retain the exact order of reads, typed
//! additions and writes. In particular, returning the word just stored still
//! requires a fresh read of the live receiver.
use super::{Effects, Result, U32, c, external_core, host, instruction, l, params, word};
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf, word_methods::Method};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const BAD: &str = "expected a closed scalar field update";
const SLOT: &str = "invalid word update storage or value";
const READ: &str = "invalid word update operand or Copy evidence";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Word,
    Bool,
    Signed,
    Float,
}

impl Scalar {
    fn decode(raw: &Value) -> Result<Self> {
        if *raw == raw_word() {
            Ok(Self::Word)
        } else if *raw == json!({"Untagged":{"Scalar":"Bool"}}) {
            Ok(Self::Bool)
        } else if *raw == json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}) {
            Ok(Self::Signed)
        } else if *raw == json!({"Untagged":{"Scalar":{"Float":"F64"}}}) {
            Ok(Self::Float)
        } else {
            Err(SLOT.into())
        }
    }
    fn ty(self) -> c::Type {
        match self {
            Self::Word => U32,
            Self::Bool => c::Type::Bool,
            Self::Signed => c::Type::I32,
            Self::Float => c::Type::F64,
        }
    }
    fn copy(self, source: &l::Source) -> Result<Value> {
        match self {
            Self::Word => readonly_host_leaf::copy_u32(source),
            Self::Bool => readonly_host_leaf::copy_bool(source),
            Self::Signed => readonly_host_leaf::copy_i32(source),
            Self::Float => readonly_host_leaf::copy_f64(source),
        }
    }
}

enum Op {
    Load(usize, Scalar),
    LoadSource(usize, Scalar),
    ResetSource(usize, usize),
    Store(usize, usize, Scalar),
    Literal(u32),
    Not(usize),
    Add(usize, usize, c::Overflow),
    FloatAdd(usize, usize),
    Unit,
}

#[derive(Clone, Copy)]
enum Argument {
    Scalar(Scalar),
    Shared,
    Transfer,
}

fn readonly(record: c::RecordId) -> c::Type {
    c::Type::External(c::ExternalType::Record {
        record,
        access: c::RecordAccess::ReadOnly,
    })
}

pub(in crate::llbc_unit) struct Plan {
    pub(super) record: l::Id,
    pub(super) result: c::Type,
    pub(super) owned: bool,
    argument: Option<Argument>,
    ops: Vec<Op>,
}
impl Plan {
    pub(super) fn is_transfer(&self, reset: u32) -> bool {
        !self.owned
            && self.result == c::Type::Unit
            && matches!(self.argument, Some(Argument::Transfer))
            && matches!(self.ops.as_slice(),[
                Op::LoadSource(0,Scalar::Word),Op::Store(0,2,Scalar::Word),
                Op::Literal(k),Op::ResetSource(0,4),Op::Unit] if *k==reset)
    }

    pub(super) fn is_bool_reload(&self, field: usize) -> bool {
        !self.owned
            && self.result == c::Type::Bool
            && matches!(self.argument, Some(Argument::Scalar(Scalar::Bool)))
            && matches!(self.ops.as_slice(),[Op::Store(a,1,Scalar::Bool),Op::Load(b,Scalar::Bool)]
                if field==*a && field==*b)
    }

    pub(super) fn is_checked_reload(&self, field: usize, delta: u32) -> bool {
        !self.owned
            && self.result == U32
            && self.argument.is_none()
            && matches!(self.ops.as_slice(),[
                Op::Load(a,Scalar::Word),Op::Literal(k),Op::Add(1,2,c::Overflow::Checked),
                Op::Store(b,3,Scalar::Word),Op::Load(c,Scalar::Word)]
                if *k==delta && *a==field && *b==field && *c==field)
    }

    pub(super) fn is_checked_writes(&self, first: u32, second: u32) -> bool {
        !self.owned
            && self.result == U32
            && self.argument.is_none()
            && matches!(self.ops.as_slice(),[
                Op::Load(0,Scalar::Word),Op::Literal(a),Op::Add(1,2,c::Overflow::Checked),
                Op::Store(0,3,Scalar::Word),
                Op::Load(0,Scalar::Word),Op::Literal(b),Op::Add(5,6,c::Overflow::Checked),
                Op::Store(0,7,Scalar::Word),Op::Load(0,Scalar::Word)] if (*a,*b)==(first,second))
    }

    pub(super) fn matches_flat(&self, change: &crate::aeneas_core::record_updates::Change) -> bool {
        use crate::aeneas_core::record_updates::Change;
        use Scalar::{Bool, Word};
        if *change == Change::OwnedReload {
            return self.owned
                && self.result == U32
                && matches!(self.argument, Some(Argument::Scalar(Word)))
                && matches!(self.ops.as_slice(),
                    [Op::Store(a, 1, Word), Op::Load(b, Word)] if a == b);
        }
        if self.owned || self.result != c::Type::Unit {
            return false;
        }
        match (*change, self.argument, self.ops.as_slice()) {
            (
                Change::WrappingAdd { field, delta },
                None,
                [
                    Op::Load(a, Word),
                    Op::Literal(k),
                    Op::Add(1, 2, c::Overflow::Wrapping),
                    Op::Store(b, 3, Word),
                    Op::Unit,
                ],
            ) => *a == field && *b == field && *k == delta,
            (Change::Set(i), Some(Argument::Scalar(Word)), [Op::Store(a, 1, Word), Op::Unit]) => {
                i == *a
            }
            (
                Change::Toggle(i),
                None,
                [
                    Op::Load(a, Bool),
                    Op::Not(1),
                    Op::Store(b, 2, Bool),
                    Op::Unit,
                ],
            ) => i == *a && i == *b,
            (
                Change::Copy { from, to },
                Some(Argument::Shared),
                [Op::LoadSource(a, Word), Op::Store(b, 2, Word), Op::Unit],
            ) => from == *a && to == *b,
            (
                Change::Swap(i, j),
                None,
                [
                    Op::Load(a, Word),
                    Op::Load(b, Word),
                    Op::Store(c, 2, Word),
                    Op::Store(d, 1, Word),
                    Op::Unit,
                ],
            ) => *a == *c && *b == *d && ((*a == i && *b == j) || (*a == j && *b == i)),
            _ => false,
        }
    }

    pub(super) fn is_signed_replacement(&self) -> bool {
        !self.owned
            && self.result == c::Type::Unit
            && matches!(self.argument, Some(Argument::Scalar(Scalar::Signed)))
            && matches!(
                self.ops.as_slice(),
                [Op::Store(0, 1, Scalar::Signed), Op::Unit]
            )
    }

    pub(super) fn is_copy_then_set(&self, from: usize, to: usize) -> bool {
        !self.owned
            && self.result == c::Type::Unit
            && matches!(self.argument, Some(Argument::Scalar(Scalar::Word)))
            && matches!(self.ops.as_slice(),
            [Op::Load(a,Scalar::Word),Op::Store(b,2,Scalar::Word),Op::Store(c,1,Scalar::Word),Op::Unit] if *a==from && *b==to && *c==from && from!=to)
    }

    fn arity(&self) -> usize {
        1 + usize::from(self.argument.is_some())
    }
    fn push(&mut self, op: Op) -> usize {
        let id = self.arity() + self.ops.len();
        self.ops.push(op);
        id
    }
    pub(super) fn parameters(&self, record: c::RecordId) -> Vec<c::Type> {
        let mut args = vec![external_core::drain_root_type(record)];
        args.extend(self.argument.map(|arg| match arg {
            Argument::Scalar(scalar) => scalar.ty(),
            Argument::Shared => readonly(record),
            Argument::Transfer => external_core::drain_root_type(record),
        }));
        args
    }
    pub(super) fn lower(&self, record: c::RecordId, effects: &mut Effects<'_>) -> c::Function {
        let root = external_core::drain_root_type(record);
        let args = self.parameters(record);
        let mut instructions = vec![];
        for op in &self.ops {
            let id = self.arity() + instructions.len();
            instructions.push(match *op {
                Op::ResetSource(field, value) => {
                    let write = effects.add(
                        &format!("reset_{id}"),
                        c::ExternalEffect::WriteDataField { record, field },
                        &[root, U32],
                        c::Type::Unit,
                    );
                    host(id, write, &[1, value])
                }
                Op::LoadSource(field, scalar) => {
                    let role = if matches!(self.argument, Some(Argument::Transfer)) {
                        c::ExternalEffect::LoadTransferSource { record, field }
                    } else {
                        c::ExternalEffect::LoadCopySource { record, field }
                    };
                    let read = effects.add(&format!("source_{id}"), role, &[args[1]], scalar.ty());
                    host(id, read, &[1])
                }
                Op::Load(field, scalar) => {
                    let read = effects.add(
                        &format!("load_{id}"),
                        match scalar {
                            Scalar::Word => c::ExternalEffect::LoadWord { record, field },
                            Scalar::Bool => c::ExternalEffect::LoadBool { record, field },
                            Scalar::Signed | Scalar::Float => {
                                c::ExternalEffect::LoadNumeric { record, field }
                            }
                        },
                        &[root],
                        scalar.ty(),
                    );
                    host(id, read, &[0])
                }
                Op::Store(field, value, scalar) => {
                    let write = effects.add(
                        &format!("store_{id}"),
                        match scalar {
                            Scalar::Signed | Scalar::Float => {
                                c::ExternalEffect::StoreNumeric { record, field }
                            }
                            Scalar::Word | Scalar::Bool => {
                                c::ExternalEffect::WriteDataField { record, field }
                            }
                        },
                        &[root, scalar.ty()],
                        c::Type::Unit,
                    );
                    host(id, write, &[0, value])
                }
                Op::Literal(n) => word(id, n),
                Op::Unit => instruction(id, c::Operation::Literal(c::Value::Unit)),
                Op::Not(v) => instruction(id, c::Operation::Not(c::ValueId(v))),
                Op::FloatAdd(a, b) => instruction(
                    id,
                    c::Operation::Numeric(c::Numeric::Float64 {
                        op: c::Arithmetic::Add,
                        left: c::ValueId(a),
                        right: c::ValueId(b),
                    }),
                ),
                Op::Add(a, b, overflow) => instruction(
                    id,
                    c::Operation::Binary {
                        ty: c::UInt::U32,
                        op: c::Arithmetic::Add,
                        overflow,
                        left: c::ValueId(a),
                        right: c::ValueId(b),
                    },
                ),
            });
        }
        let last = c::ValueId(self.arity() + instructions.len() - 1);
        c::Function {
            parameters: args.clone(),
            result: self.result,
            blocks: vec![c::Block {
                parameters: params(0, &args),
                instructions,
                terminator: c::Terminator::Return(last),
            }],
        }
    }
}

pub(in crate::llbc_unit) fn candidate(
    source: &l::Source,
    d: &l::Declaration,
    sig: &l::Signature,
) -> bool {
    let [first, rest @ ..] = sig.inputs.as_slice() else {
        return false;
    };
    let arg = match first.get() {
        l::Type::Ref(_, inner, l::Mutability::Mut) => inner.get(),
        owned if d.body["Structured"]["locals"]["locals"][1]["mutable"] == true => owned,
        _ => return false,
    };
    let l::Type::Adt(adt) = arg else { return false };
    let Some(Some(ty)) = source.translated.type_decls.get(adt.id) else {
        return false;
    };
    ty.item_meta.is_local
        && ty.kind["Struct"].as_array().is_some_and(|fields| {
            !fields.is_empty() && fields.iter().all(|f| Scalar::decode(&f["ty"]).is_ok())
        })
        && (rest.is_empty()
            || matches!(rest,[v] if matches!(crate::scalar_core::ty(v.get()),Ok(U32 | c::Type::Bool | c::Type::I32 | c::Type::F64)))
            || matches!(rest,[v] if matches!(v.get(), l::Type::Ref(_,inner,l::Mutability::Shared | l::Mutability::Mut)
                if matches!(inner.get(), l::Type::Adt(other) if other.id==adt.id))))
        && matches!(
            crate::scalar_core::ty(sig.output.get()),
            Ok(c::Type::Unit | U32 | c::Type::Bool | c::Type::I32 | c::Type::F64)
        )
}
fn raw_word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn local(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}
fn number(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or_else(|| SLOT.to_string())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Unused,
    Live,
    Ready(usize),
    Moved,
    Dead,
}
struct Body<'a> {
    source: &'a l::Source,
    receiver: Value,
    source_place: Option<Value>,
    fields: &'a [Value],
    slots: &'a [Value],
    locals: Vec<Slot>,
    plan: Plan,
}

impl Body<'_> {
    fn field(&self, place: &Value) -> Result<usize> {
        self.field_of(place, &self.receiver)
    }
    fn field_of(&self, place: &Value, receiver: &Value) -> Result<usize> {
        let i = number(&place["kind"]["Projection"][1]["Field"][1])?;
        let field = self.fields.get(i).ok_or(SLOT)?;
        if *place != json!({"kind":{"Projection":[receiver,{"Field":[null,i]}]},"ty":field["ty"]}) {
            return Err(SLOT.into());
        }
        Ok(i)
    }
    fn ready(&self, place: &Value) -> Result<(usize, usize)> {
        let i = number(&place["kind"]["Local"])?;
        if i < 2
            || (i == 2 && self.source_place.is_some())
            || *place != local(i, &self.slots.get(i).ok_or(SLOT)?["ty"])
        {
            return Err(SLOT.into());
        }
        let Some(Slot::Ready(id)) = self.locals.get(i) else {
            return Err(SLOT.into());
        };
        Ok((i, *id))
    }
    fn operand(&mut self, v: &Value, scalar: Scalar) -> Result<usize> {
        if let Some(place) = v.get("Move") {
            if *v != json!({"Move":place}) || Scalar::decode(&place["ty"])? != scalar {
                return Err(READ.into());
            }
            let (i, id) = self.ready(place)?;
            self.locals[i] = Slot::Moved;
            return Ok(id);
        }
        if let Some(value) = v["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1].as_str() {
            let n = value.parse::<u32>().map_err(|_| READ)?;
            if scalar != Scalar::Word
                || *v
                    != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":raw_word()}}})
            {
                return Err(READ.into());
            }
            return Ok(self.plan.push(Op::Literal(n)));
        }
        let place = &v["Copy"][0];
        if Scalar::decode(&place["ty"])? != scalar
            || *v != json!({"Copy":[place,scalar.copy(self.source)?]})
        {
            return Err(READ.into());
        }
        if place["kind"].get("Local").is_some() {
            return Ok(self.ready(place)?.1);
        }
        if let Some(source) = &self.source_place {
            if self.locals[2] != Slot::Ready(1) {
                return Err(SLOT.into());
            }
            let field = self.field_of(place, source)?;
            return Ok(self.plan.push(Op::LoadSource(field, scalar)));
        }
        let field = self.field(place)?;
        Ok(self.plan.push(Op::Load(field, scalar)))
    }
    fn assign(&mut self, dest: &Value, rhs: &Value) -> Result<()> {
        let scalar = Scalar::decode(&dest["ty"])?;
        let value = if let Some(use_) = rhs.get("Use") {
            if *rhs != json!({"Use":[use_[0],"Yes"]}) {
                return Err(READ.into());
            }
            self.operand(&use_[0], scalar)?
        } else if let Some(op) = rhs.get("UnaryOp") {
            if scalar != Scalar::Bool || *rhs != json!({"UnaryOp":["Not",op[1]]}) {
                return Err(READ.into());
            }
            let id = self.operand(&op[1], scalar)?;
            self.plan.push(Op::Not(id))
        } else {
            let op = &rhs["BinaryOp"];
            let overflow = match scalar {
                Scalar::Word => "Panic",
                Scalar::Float => "Wrap",
                _ => return Err(READ.into()),
            };
            if *rhs != json!({"BinaryOp":[{"Add":overflow},op[1],op[2]]}) {
                return Err(READ.into());
            }
            let left = self.operand(&op[1], scalar)?;
            let right = self.operand(&op[2], scalar)?;
            self.plan.push(if scalar == Scalar::Float {
                Op::FloatAdd(left, right)
            } else {
                Op::Add(left, right, c::Overflow::Checked)
            })
        };
        self.store(dest, value, scalar)
    }

    fn store(&mut self, dest: &Value, value: usize, scalar: Scalar) -> Result<()> {
        if let Some(id) = dest["kind"].get("Local") {
            let id = number(id)?;
            if id <= self.plan.arity()
                || *dest != local(id, &self.slots.get(id).ok_or(SLOT)?["ty"])
                || self.locals.get(id) != Some(&Slot::Live)
            {
                return Err(SLOT.into());
            }
            self.locals[id] = Slot::Ready(value);
        } else if let Some(source) = &self.source_place
            && matches!(self.plan.argument, Some(Argument::Transfer))
            && let Ok(field) = self.field_of(dest, source)
        {
            if self.locals[2] != Slot::Ready(1) || scalar != Scalar::Word {
                return Err(SLOT.into());
            }
            self.plan.push(Op::ResetSource(field, value));
        } else {
            let field = self.field(dest)?;
            self.plan.push(Op::Store(field, value, scalar));
        }
        Ok(())
    }
    // Only a proven intrinsic can be erased into arithmetic. Keep its
    // arguments in source order and account for every unwind statement.
    fn wrapping(&mut self, raw: &Value) -> Result<()> {
        let call: l::CallStatement = serde_json::from_value(raw.clone()).map_err(|_| READ)?;
        let context = crate::scalar_core::RecordContext {
            word_source: Some(&self.source.translated),
            ..Default::default()
        };
        let args = &raw["call"]["args"];
        let dest = &raw["dest"];
        let fun = &raw["call"]["func"]["Regular"];
        let id = number(&fun["kind"]["Fun"])?;
        let empty = json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]});
        if *raw
            != json!({"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":empty}},"args":args,"safety":"Inherit"},"dest":dest,"on_unwind":raw["on_unwind"]})
            || !matches!(
                context.word_method(&call)?,
                Some((Method::Wrap(c::Arithmetic::Add), U32))
            )
            || Scalar::decode(&dest["ty"])? != Scalar::Word
            || !dest["kind"]["Local"].is_u64()
        {
            return Err(READ.into());
        }
        let cleanup = raw["on_unwind"]["statements"].as_array().ok_or(SLOT)?;
        let expected = (1..=self.plan.arity())
            .rev()
            .filter(|&i| self.locals[i] != Slot::Dead)
            .map(|i| json!({"StorageDead":i}))
            .chain([json!("UnwindResume")]);
        if !cleanup.iter().map(|s| s["kind"].clone()).eq(expected) {
            return Err(SLOT.into());
        }
        let left = self.operand(&args[0], Scalar::Word)?;
        let right = self.operand(&args[1], Scalar::Word)?;
        let value = self.plan.push(Op::Add(left, right, c::Overflow::Wrapping));
        self.store(dest, value, Scalar::Word)
    }
    fn step(&mut self, k: &Value, result: &Value) -> Result<()> {
        if let Some(n) = k.get("StorageDead") {
            let i = number(n)?;
            let Some(slot) = self.locals.get_mut(i) else {
                return Err(SLOT.into());
            };
            if *k != json!({"StorageDead":i})
                || i == 0
                || !matches!(slot, Slot::Moved | Slot::Ready(_))
            {
                return Err(SLOT.into());
            }
            *slot = Slot::Dead;
            return Ok(());
        }
        if self.locals[1] == Slot::Dead || self.locals[0] != Slot::Live {
            return Err(SLOT.into());
        }
        if let Some(n) = k.get("StorageLive") {
            let i = number(n)?;
            if *k != json!({"StorageLive":i}) || self.locals.get(i) != Some(&Slot::Unused) {
                return Err(SLOT.into());
            }
            self.locals[i] = Slot::Live;
            return Ok(());
        }
        if let Some(read) = k["Borrowck"].get("FakeRead") {
            if *k != json!({"Borrowck":{"FakeRead":read}}) {
                return Err(SLOT.into());
            }
            self.ready(read)?;
            return Ok(());
        }
        if let Some(call) = k.get("Call") {
            if *k != json!({"Call":call}) {
                return Err(READ.into());
            }
            return self.wrapping(call);
        }
        let dest = &k["Assign"][0];
        let rhs = &k["Assign"][1];
        if *k != json!({"Assign":[dest,rhs]}) {
            return Err(SLOT.into());
        }
        if *dest != local(0, result) {
            return self.assign(dest, rhs);
        }
        if !self.plan.ops.iter().any(|op| matches!(op, Op::Store(..))) {
            return Err(BAD.into());
        }
        let id = if self.plan.result != c::Type::Unit {
            // No saved scalar can stand for an observation after a setter.
            let operand = &rhs["Use"][0];
            self.field(&operand["Copy"][0])?;
            if *rhs != json!({"Use":[operand,"Yes"]}) {
                return Err(READ.into());
            }
            self.operand(operand, Scalar::decode(result)?)?
        } else {
            if *rhs != json!({"Aggregate":[{"Adt":[result["Untagged"]["Adt"],null,null]},[]]}) {
                return Err(BAD.into());
            }
            self.plan.push(Op::Unit)
        };
        self.locals[0] = Slot::Ready(id);
        Ok(())
    }
}

pub(in crate::llbc_unit) fn check(source: &l::Source, d: &l::Declaration) -> Result<Plan> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let arity = number(&b["locals"]["arg_count"])?;
    let has_source = arity == 2
        && slots
            .get(2)
            .is_some_and(|v| v["ty"]["Untagged"].get("Ref").is_some());
    if !matches!(arity, 1 | 2)
        || slots.len() <= arity
        || d.body.as_object().is_none_or(|v| v.len() != 1)
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
        || !d.item_meta.attr_info.public
        || !nominals::closed_local(d)
        || d.src != "Normal"
        || d.item_meta.name.len() != 2
        || d.item_meta.name[0].ident() != Some(source.translated.crate_name.as_str())
        || !slots.iter().enumerate().all(|(i, v)| {
            v["index"] == i
                && v["borrowck_constraints"] == json!([])
                && v["drop_flag_for"].is_null()
                && (i < 2 || (i == 2 && has_source) || Scalar::decode(&v["ty"]).is_ok())
        })
    {
        return Err(BAD.into());
    }
    let result = &slots[0]["ty"];
    let ty = &slots[1]["ty"];
    let owned = ty["Untagged"].get("Adt").is_some();
    let nominal = if owned { ty } else { &ty["Untagged"]["Ref"][1] };
    let (layout, fields) = nominals::product(source, nominal)?;
    let parameter = if owned {
        ty.clone()
    } else {
        json!({"Untagged":{"Ref":[{"Var":{"Free":0}},nominal,"Mut"]}})
    };
    let mut args = vec![&parameter];
    let mut binders = nominals::binders(!owned);
    let mut regions = if owned { 0 } else { 2 };
    let mut source_place = None;
    let source_param;
    let argument = if has_source {
        // Shared borrows have a further region from the reborrow.
        // A writable source uses body region 2 and has no reborrow.
        let other = &slots[2]["ty"];
        let transfer = other["Untagged"]["Ref"][2] == "Mut";
        let (borrow, region) = if transfer { ("Mut", 2) } else { ("Shared", 3) };
        if owned
            || slots[2]["mutable"] != false
            || *other != json!({"Untagged":{"Ref":[{"Body":region},nominal,borrow]}})
        {
            return Err(BAD.into());
        }
        let mut second = binders["regions"][0].clone();
        second["index"] = json!(1);
        binders["regions"].as_array_mut().ok_or(BAD)?.push(second);
        regions = region + 1;
        source_param = json!({"Untagged":{"Ref":[{"Var":{"Free":1}},nominal,borrow]}});
        args.push(&source_param);
        source_place = Some(json!({"kind":{"Projection":[local(2,other),"Deref"]},"ty":nominal}));
        Some(if transfer {
            Argument::Transfer
        } else {
            Argument::Shared
        })
    } else if arity == 2 {
        args.push(&slots[2]["ty"]);
        Some(Argument::Scalar(Scalar::decode(&slots[2]["ty"])?))
    } else {
        None
    };
    if slots[1]["mutable"] != owned
        || slots[0]["mutable"] != true
        || b["bound_body_regions"] != regions
        || (!owned && *ty != json!({"Untagged":{"Ref":[{"Body":1},nominal,"Mut"]}}))
        || d.signature != nominals::signature(&args, result)
        || serde_json::to_value(&d.generics).ok() != Some(binders)
        || fields.is_empty()
        || fields.iter().any(|f| {
            Scalar::decode(&f["ty"]).is_err()
                || f["is_positional"] != false
                || !f["name"].is_string()
        })
    {
        return Err(BAD.into());
    }
    let output = if let Ok(scalar) = Scalar::decode(result) {
        scalar.ty()
    } else {
        nominals::unit(source, result)?;
        c::Type::Unit
    };
    let arg = local(1, ty);
    let mut body = Body {
        receiver: if owned {
            arg
        } else {
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":nominal})
        },
        plan: Plan {
            record: layout.def_id,
            result: output,
            owned,
            argument,
            ops: vec![],
        },
        source,
        source_place,
        fields,
        slots,
        locals: vec![Slot::Unused; slots.len()],
    };
    body.locals[0] = Slot::Live;
    body.locals[1] = Slot::Ready(0);
    if arity == 2 {
        body.locals[2] = Slot::Ready(1);
    }
    let steps = b["body"]["statements"].as_array().ok_or(BAD)?;
    let [start, work @ .., end] = steps.as_slice() else {
        return Err(BAD.into());
    };
    let mut seen = BTreeSet::new();
    if start["kind"] != json!({"StorageLive":0})
        || end["kind"] != "Return"
        || !b["body"]["id"].is_u64()
        || !steps
            .iter()
            .all(|s| s["id"].as_u64().is_some_and(|id| seen.insert(id)))
    {
        return Err(BAD.into());
    }
    let mut blocks = BTreeSet::from([number(&b["body"]["id"])?]);
    for step in work {
        if let Some(call) = step["kind"].get("Call") {
            let unwind = &call["on_unwind"];
            if !blocks.insert(number(&unwind["id"])?)
                || !unwind["statements"]
                    .as_array()
                    .ok_or(BAD)?
                    .iter()
                    .all(|s| s["id"].as_u64().is_some_and(|id| seen.insert(id)))
            {
                return Err(BAD.into());
            }
        }
        body.step(&step["kind"], result)?;
    }
    if !matches!(body.locals[0], Slot::Ready(_))
        || body.locals[1..].iter().any(|s| *s != Slot::Dead)
    {
        return Err(SLOT.into());
    }
    let exact = match argument {
        Some(Argument::Shared) => matches!(body.plan.ops.as_slice(),
            [Op::LoadSource(_,ty), Op::Store(_,2,other), Op::Unit] if ty==other),
        Some(Argument::Transfer) => matches!(body.plan.ops.as_slice(),
            [Op::LoadSource(a,Scalar::Word), Op::Store(_,2,Scalar::Word),
             Op::Literal(_), Op::ResetSource(b,4), Op::Unit] if a==b),
        _ => true,
    };
    if !exact {
        return Err(BAD.into());
    }
    Ok(body.plan)
}

#[cfg(test)]
mod numeric_tests;

#[cfg(test)]
mod transfer_tests;
