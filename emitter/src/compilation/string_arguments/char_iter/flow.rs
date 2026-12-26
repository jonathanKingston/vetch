//! Keep an immutable suffix, the accumulator and optional index on the
//! loop backedge. A char is the code point at the head of that suffix.
//! Every permitted String::push operand aliases that unmodified char.
use super::*;
use crate::scalar_core::{RecordContext, word_methods::Method};
use c::{Arithmetic, BlockId, CharPart, Comparison, Edge, Overflow, Terminator};

fn literal(n: u32) -> Op {
    Op::Literal(c::Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    })
}
fn number(arg: &Value) -> Result<u32> {
    let n = arg["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<u32>().ok())
        .ok_or(ACTION)?;
    if *arg
        != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word("U32")}}})
    {
        return Err(ACTION.into());
    }
    Ok(n)
}
fn character(arg: &Value) -> Result<char> {
    let ch = arg["Const"]["Untagged"]["kind"]["Char"]
        .as_str()
        .and_then(|s| s.chars().next())
        .ok_or(ACTION)?;
    if *arg != json!({"Const":{"Untagged":{"kind":{"Char":ch},"ty":char_ty()}}}) {
        return Err(ACTION.into());
    }
    Ok(ch)
}
fn fake(place: &Value) -> Value {
    json!({"Borrowck":{"FakeRead":place}})
}
fn edge(target: BlockId, arguments: Vec<Id>) -> Edge {
    Edge { target, arguments }
}

impl Frame<'_> {
    pub(super) fn lower_count(&self, steps: &[&Value]) -> Result<c::Function> {
        let cast = self.output == WORD;
        let iter = 2 + usize::from(cast);
        let result = if cast { 2 } else { 0 };
        let input = iter + 1;
        self.check(self.slots.len() == input + 1 && self.ty(result) == &e::usize_type())?;
        let mut code = steps.iter().copied();
        self.check(code.next() == Some(&json!({"StorageLive":0})))?;
        for i in 2..=input {
            self.check(code.next() == Some(&json!({"StorageLive":i})))?;
        }
        self.check(code.next() == Some(&self.reborrow(input, 1, "Shared")?))?;
        let chars = code.next().ok_or(BAD)?;
        self.call(chars, iter, &[input])?;
        self.check(code.next() == Some(&json!({"StorageDead":input})))?;
        let count = code.next().ok_or(BAD)?;
        self.call(count, result, &[iter])?;
        self.count(iter, func(&chars["Call"]), func(&count["Call"]))?;
        self.check(code.next() == Some(&json!({"StorageDead":iter})))?;
        if cast {
            let step = json!({"Assign":[self.place(0),{"UnaryOp":[{"Cast":word("U32")["Untagged"]},{"Move":self.place(result)}]}]});
            self.check(
                code.next() == Some(&step) && code.next() == Some(&json!({"StorageDead":result})),
            )?;
        }
        self.check(
            code.next() == Some(&json!({"StorageDead":1}))
                && code.next() == Some(&json!("Return"))
                && code.next().is_none(),
        )?;
        Graph::build(self, None, None)
    }

    fn initial(&self, k: &Value) -> Result<Option<u32>> {
        if self.output == WORD {
            let arg = &k["Assign"][1]["Use"][0];
            self.check(*k == json!({"Assign":[self.place(self.owner),{"Use":[arg,"Yes"]}]}))?;
            return Ok(Some(number(arg)?));
        }
        self.call(k, self.owner, &[])?;
        self.collection(&k["Call"], true)?;
        Ok(None)
    }
    pub(super) fn lower(&mut self, seq: &[&Value]) -> Result<c::Function> {
        let owner = self.owner;
        let gate = owner == 3;
        self.check(seq.first().copied() == Some(&json!({"StorageLive":0})))?;
        let mut code = &seq[1..];
        while let Some(&k) = code.first() {
            let i = id(&k["StorageLive"])?;
            if i == owner {
                break;
            }
            self.check(
                self.output == WORD
                    && i > owner
                    && i < self.slots.len()
                    && self.scratch.last().is_none_or(|&prev| prev < i)
                    && self.slots[i]["mutable"] == true
                    && [boolean(), word("U32")].contains(self.ty(i))
                    && *k == json!({"StorageLive":i}),
            )?;
            self.scratch.insert(i);
            code = &code[1..];
        }
        let suffix = owner + 2 + usize::from(self.output != WORD) + self.scratch.len();
        self.check(
            code.len() >= suffix + 7
                && *code[0] == json!({"StorageLive":owner})
                && *code[2] == fake(&self.place(owner)),
        )?;
        let initial = self.initial(code[1])?;
        let (body, tail) = code[3..].split_at(code.len() - 3 - suffix);
        let actions = if gate {
            let [start, assign, test, dead] = body else {
                return Err(BAD.into());
            };
            self.check(
                **start == json!({"StorageLive":4})
                    && **assign == self.use_copy(4, self.place(2))?
                    && **dead == json!({"StorageDead":4}),
            )?;
            let (yes, no) = self.branch(test, 4)?;
            self.check(no.is_empty())?;
            self.loop_body(&yes, 5)?
        } else {
            self.loop_body(body, 3)?
        };
        self.check(self.scratch.iter().all(|&i| i > actions.ch))?;
        let mut end = tail.iter().copied();
        if self.output == WORD {
            self.check(end.next() == Some(&self.use_copy(0, self.place(owner))?))?;
        } else {
            self.check(end.next() == Some(&self.use_move(0, owner)))?;
            self.release(end.next().ok_or(BAD)?, false)?;
        }
        for i in std::iter::once(owner)
            .chain(self.scratch.iter().rev().copied())
            .chain((1..owner).rev())
        {
            self.check(end.next() == Some(&json!({"StorageDead":i})))?;
        }
        self.check(end.next() == Some(&json!("Return")) && end.next().is_none())?;
        Graph::build(self, Some(actions), initial)
    }
}

type Bindings = BTreeMap<usize, (Id, Type)>;
#[derive(Clone)]
struct State {
    block: BlockId,
    values: Bindings,
    live: BTreeSet<usize>,
    loan: Option<usize>,
    pending_unit: Option<usize>,
}

impl State {
    fn get(&self, key: usize) -> Result<Id> {
        Ok(self.values.get(&key).ok_or(ACTION)?.0)
    }
    fn take(&mut self, key: usize) -> Result<(Id, Type)> {
        self.values.remove(&key).ok_or_else(|| ACTION.into())
    }
    fn args(&self) -> Vec<Id> {
        self.values.values().map(|v| v.0).collect()
    }
}

struct Graph<'a, 'b> {
    f: &'a Frame<'b>,
    ch: usize,
    index: Option<usize>,
    header: BlockId,
    next: usize,
    blocks: Vec<c::Block>,
}

impl<'a, 'b> Graph<'a, 'b> {
    fn fresh(&mut self) -> Id {
        let n = self.next;
        self.next += 1;
        Id(n)
    }
    fn start(&mut self, types: &[Type]) -> (BlockId, Vec<Id>) {
        let block = BlockId(self.blocks.len());
        let ids = types.iter().map(|_| self.fresh()).collect::<Vec<_>>();
        let parameters = ids.iter().copied().zip(types.iter().copied()).collect();
        self.blocks.push(c::Block {
            parameters,
            instructions: vec![],
            terminator: Terminator::Trap(c::Trap::Explicit),
        });
        (block, ids)
    }
    fn emit(&mut self, block: BlockId, operation: Op) -> Id {
        let result = self.fresh();
        self.blocks[block.0]
            .instructions
            .push(c::Instruction { result, operation });
        result
    }
    fn build(
        f: &'a Frame<'b>,
        actions: Option<Loop<'_>>,
        initial: Option<u32>,
    ) -> Result<c::Function> {
        let mut g = Self {
            f,
            ch: actions.as_ref().map_or(0, |a| a.ch),
            index: actions.as_ref().and_then(|a| a.index),
            header: BlockId(1),
            blocks: vec![],
            next: 0,
        };
        let mut parameters = vec![Type::Str];
        if f.owner == 3 {
            parameters.push(Type::Bool)
        }
        let (entry, inputs) = g.start(&parameters);
        let accum = if actions.is_some() { f.output } else { INDEX };
        let size = |value| {
            Op::Literal(c::Value::UInt {
                ty: UInt::Usize,
                value,
            })
        };
        let acc = match accum {
            INDEX => g.emit(entry, size(0)),
            WORD => g.emit(entry, literal(initial.ok_or(ACTION)?)),
            Type::String => {
                let empty = g.emit(entry, Op::Literal(c::Value::Str("".into())));
                g.emit(entry, Op::StringFromStr(empty))
            }
            Type::Vector(elem) => g.emit(entry, Op::VectorEmpty(elem)),
            _ => return Err(ACTION.into()),
        };
        let mut carried = vec![Type::Str, accum];
        let mut args = vec![inputs[0], acc];
        if g.index.is_some() {
            carried.push(WORD);
            args.push(g.emit(entry, literal(0)))
        }
        let (header, items) = g.start(&carried);
        let (body, values) = g.start(&carried);
        let (done, out) = g.start(&[accum]);
        g.blocks[entry.0].terminator = if f.owner == 3 {
            Terminator::Branch {
                condition: inputs[1],
                yes: edge(header, args),
                no: edge(done, vec![acc]),
            }
        } else {
            Terminator::Jump(edge(header, args))
        };
        let condition = g.emit(header, Op::StrIsEmpty(items[0]));
        g.blocks[header.0].terminator = Terminator::Branch {
            condition,
            yes: edge(done, vec![items[1]]),
            no: edge(body, items),
        };
        let result = if f.output != accum {
            g.emit(
                done,
                Op::Cast {
                    value: out[0],
                    target: UInt::U32,
                },
            )
        } else {
            out[0]
        };
        g.blocks[done.0].terminator = Terminator::Return(result);
        if let Some(actions) = actions {
            let point = g.emit(
                body,
                Op::StrChar {
                    view: values[0],
                    part: CharPart::CodePoint,
                },
            );
            let mut env = BTreeMap::from([
                (1, (values[0], Type::Str)),
                (f.owner, (values[1], f.output)),
                (actions.ch, (point, WORD)),
            ]);
            if let Some(index) = actions.index {
                env.insert(index, (values[2], WORD));
            }
            let state = State {
                block: body,
                values: env,
                live: BTreeSet::new(),
                loan: None,
                pending_unit: actions.tail_unit,
            };
            g.lower(state, &actions.body)?;
        } else {
            // Count Unicode scalars in usize. If present, the source's
            // integer cast happens only after the last iteration.
            let rest = g.emit(
                body,
                Op::StrChar {
                    view: values[0],
                    part: CharPart::Rest,
                },
            );
            let right = g.emit(body, size(1));
            let count = g.emit(
                body,
                Op::Binary {
                    ty: UInt::Usize,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: values[1],
                    right,
                },
            );
            g.blocks[body.0].terminator = Terminator::Jump(edge(header, vec![rest, count]));
        }
        Ok(c::Function {
            parameters,
            result: f.output,
            blocks: g.blocks,
        })
    }

    fn temp(&self, i: usize) -> bool {
        i > self.ch && i < self.f.slots.len()
    }
    fn readable(&self, i: usize) -> bool {
        self.temp(i)
            || i == self.ch
            || Some(i) == self.index
            || (i == self.f.owner && self.f.output == WORD)
    }
    fn destination(&self, s: &State, i: usize) -> Result<()> {
        if s.pending_unit == Some(i)
            || (i == self.f.owner && self.f.output == WORD)
            || ((s.live.contains(&i) || self.f.scratch.contains(&i))
                && s.loan != Some(i)
                && !s.values.contains_key(&i))
        {
            Ok(())
        } else {
            Err(ACTION.into())
        }
    }
    fn moved(&self, s: &mut State, op: &Value, ty: &Value) -> Result<Id> {
        let i = moved(op)?;
        if !self.temp(i) || self.f.ty(i) != ty || *op != json!({"Move":self.f.place(i)}) {
            return Err(ACTION.into());
        }
        Ok(s.take(i)?.0)
    }
    fn operand(&mut self, s: &mut State, arg: &Value, ty: &Value) -> Result<Id> {
        let f = self.f;
        if let Some(copy) = arg.get("Copy") {
            let src = local(&copy[0])?;
            f.check(
                self.readable(src)
                    && f.ty(src) == ty
                    && *arg == json!({"Copy":[f.place(src),f.copy(ty)?]}),
            )?;
            s.get(src)
        } else if arg.get("Move").is_some() {
            self.moved(s, arg, ty)
        } else {
            let constant = if ty == &char_ty() {
                character(arg)? as u32
            } else if ty == &word("U32") {
                number(arg)?
            } else {
                return Err(ACTION.into());
            };
            Ok(self.emit(s.block, literal(constant)))
        }
    }

    fn binary(&mut self, s: &mut State, dst: usize, expr: &Value) -> Result<(Id, Type)> {
        let f = self.f;
        let op = &expr["BinaryOp"];
        f.check(*expr == json!({"BinaryOp":[op[0],op[1],op[2]]}))?;
        if *f.ty(dst) == word("U32") {
            // Preserve the panic edge of the checked MIR operation.
            f.check(f.scratch.contains(&dst))?;
            let kind = if op[0] == json!({"Add":"Panic"}) {
                Arithmetic::Add
            } else if op[0] == json!({"Sub":"Panic"}) {
                Arithmetic::Sub
            } else if op[0] == json!({"Mul":"Panic"}) {
                Arithmetic::Mul
            } else {
                return Err(ACTION.into());
            };
            let left = self.operand(s, &op[1], &word("U32"))?;
            let right = self.operand(s, &op[2], &word("U32"))?;
            let action = Op::Binary {
                ty: UInt::U32,
                op: kind,
                overflow: Overflow::Checked,
                left,
                right,
            };
            Ok((self.emit(s.block, action), WORD))
        } else {
            f.check(*f.ty(dst) == boolean())?;
            let comparison = match op[0].as_str() {
                Some("Eq") => Comparison::Equal,
                Some("Ne") => Comparison::NotEqual,
                Some("Lt") => Comparison::Less,
                Some("Le") => Comparison::LessEqual,
                Some("Gt") => Comparison::Greater,
                Some("Ge") => Comparison::GreaterEqual,
                _ => return Err(ACTION.into()),
            };
            let left = self.operand(s, &op[1], &char_ty())?;
            let right = self.operand(s, &op[2], &char_ty())?;
            Ok((
                self.emit(
                    s.block,
                    Op::Compare {
                        ty: WORD,
                        op: comparison,
                        left,
                        right,
                    },
                ),
                Type::Bool,
            ))
        }
    }

    fn assign(&mut self, s: &mut State, k: &Value) -> Result<()> {
        let f = self.f;
        let dst = local(&k["Assign"][0])?;
        self.destination(s, dst)?;
        let expr = &k["Assign"][1];
        f.check(*k == json!({"Assign":[f.place(dst),expr]}))?;
        if s.pending_unit == Some(dst) {
            f.check(
                *expr == json!({"Aggregate":[{"Adt":[unit()["Untagged"]["Adt"],null,null]},[]]}),
            )?;
            s.pending_unit = None;
            return Ok(());
        }
        let ty = f.ty(dst);
        let (value, kind) = if let Some(copy) = expr["Use"][0].get("Copy") {
            let src = local(&copy[0])?;
            f.check(self.readable(src) && *k == f.use_copy(dst, f.place(src))?)?;
            *s.values.get(&src).ok_or(ACTION)?
        } else if expr["Use"][0].get("Move").is_some() {
            let src = moved(&expr["Use"][0])?;
            f.check(self.temp(src) && *ty == *f.ty(src) && *k == f.use_move(dst, src))?;
            s.take(src)?
        } else if let Some(value) = expr["Use"][0]["Const"]["Untagged"]["kind"]["Bool"].as_bool() {
            f.check(*ty==boolean() && *expr==json!({"Use":[{"Const":{"Untagged":{"kind":{"Bool":value},"ty":boolean()}}},"Yes"]}))?;
            (
                self.emit(s.block, Op::Literal(c::Value::Bool(value))),
                Type::Bool,
            )
        } else if expr.get("BinaryOp").is_some() {
            self.binary(s, dst, expr)?
        } else if expr["UnaryOp"][0] == "Not" {
            let arg = &expr["UnaryOp"][1];
            f.check(*ty == boolean() && *expr == json!({"UnaryOp":["Not",arg]}))?;
            let value = self.operand(s, arg, &boolean())?;
            (self.emit(s.block, Op::Not(value)), Type::Bool)
        } else if let Some(op) = expr.get("UnaryOp") {
            let source = moved(&op[1])?;
            f.check(
                self.temp(source) && *expr == json!({"UnaryOp":[{"Cast":ty["Untagged"]},op[1]]}),
            )?;
            let raw = f.ty(source);
            let value = self.moved(s, &op[1], raw)?;
            if *ty == word("U32") && (*raw == char_ty() || *raw == e::usize_type()) {
                (value, WORD)
            } else if (*raw == char_ty() && *ty == word("U8"))
                || (*raw == word("U8") && *ty == word("U32"))
            {
                let target = if *ty == word("U8") {
                    UInt::U8
                } else {
                    UInt::U32
                };
                (
                    self.emit(s.block, Op::Cast { value, target }),
                    Type::UInt(target),
                )
            } else {
                return Err(ACTION.into());
            }
        } else if f.output != WORD
            && s.loan.is_none()
            && *k == f.reference(dst, f.place(f.owner), "TwoPhaseMut")?
        {
            s.loan = Some(dst);
            return Ok(());
        } else {
            return Err(ACTION.into());
        };
        s.values.insert(dst, (value, kind));
        Ok(())
    }
    fn call(&mut self, s: &mut State, k: &Value) -> Result<()> {
        let f = self.f;
        let call = &k["Call"];
        let dst = local(&call["dest"])?;
        self.destination(s, dst)?;
        let [left, right] = call["call"]["args"].as_array().ok_or(ACTION)?.as_slice() else {
            return Err(ACTION.into());
        };
        if f.output == WORD {
            let statement: l::CallStatement =
                serde_json::from_value(call.clone()).map_err(|_| ACTION)?;
            let context = RecordContext {
                word_source: Some(&f.source.translated),
                ..Default::default()
            };
            let Some((Method::Wrap(op), WORD)) = context.word_method(&statement)? else {
                return Err(ACTION.into());
            };
            f.check(*f.ty(dst)==word("U32") && *k==json!({"Call":{"dest":f.place(dst),
                "call":{"safety":"Inherit","func":{"Regular":func(call)},"args":[left,right]},"on_unwind":call["on_unwind"]}}))?;
            f.cleanup(&call["on_unwind"], true)?;
            let left = self.moved(s, left, &word("U32"))?;
            let right = if right.get("Move").is_some() {
                self.moved(s, right, &word("U32"))?
            } else {
                self.emit(s.block, literal(number(right)?))
            };
            let value = self.emit(
                s.block,
                Op::Binary {
                    ty: UInt::U32,
                    op,
                    overflow: Overflow::Wrapping,
                    left,
                    right,
                },
            );
            s.values.insert(dst, (value, WORD));
        } else {
            let loan = s.loan.take().ok_or(ACTION)?;
            let src = moved(right)?;
            f.check(self.temp(src) && *f.ty(dst) == unit() && moved(left)? == loan)?;
            f.call(k, dst, &[loan, src])?;
            f.collection(call, false)?;
            if s.pending_unit == Some(dst) {
                s.pending_unit = None;
            }
            let acc = s.get(f.owner)?;
            let action = if f.output == VEC {
                let value = self.moved(s, right, &word("U32"))?;
                Op::VectorAppendWithCapacityTrap { vector: acc, value }
            } else {
                self.moved(s, right, &char_ty())?;
                let view = self.emit(
                    s.block,
                    Op::StrChar {
                        view: s.get(1)?,
                        part: CharPart::First,
                    },
                );
                Op::StringAppendStr { owned: acc, view }
            };
            s.values
                .insert(f.owner, (self.emit(s.block, action), f.output));
        }
        Ok(())
    }

    fn carry(&mut self, s: &State) -> State {
        let types = s.values.values().map(|v| v.1).collect::<Vec<_>>();
        let (target, ids) = self.start(&types);
        let mut child = s.clone();
        child.block = target;
        for (v, id) in child.values.values_mut().zip(ids) {
            v.0 = id
        }
        child
    }

    fn fork<'c>(&mut self, s: &State, mut arm: Vec<&'c Value>, rest: &[&'c Value]) -> Result<Edge> {
        let child = self.carry(s);
        let target = child.block;
        arm.extend_from_slice(rest);
        self.lower(child, &arm)?;
        Ok(edge(target, s.args()))
    }

    // Several literals may target a shared arm. Compile each action once,
    // then thread the original scalar and accumulator through the tests.
    fn char_switch<'c>(&mut self, mut s: State, test: &'c Value, rest: &[&'c Value]) -> Result<()> {
        let f = self.f;
        let arg = &test["data"]["scrutinee"]["Value"];
        let src = local(&arg["Copy"][0])?;
        self.operand(&mut s, arg, &char_ty())?;
        let arms = test["branches"].as_array().ok_or(ACTION)?;
        let labels = test["data"]["branches"].as_array().ok_or(ACTION)?;
        let fallback = id(&test["data"]["fallback"])?;
        f.check(s.loan.is_none() && !labels.is_empty() && labels.len()<=32 && arms.len()<=labels.len()+1
          && fallback<arms.len()
          && *test==json!({"data":{"scrutinee":{"Value":arg},"branches":labels,"fallback":fallback},"branches":arms}))?;
        let mut seen = BTreeSet::new();
        let mut used = BTreeSet::from([fallback]);
        let mut cases = Vec::new();
        for pair in labels {
            let tag = character(&json!({"Const":pair[0]}))?;
            let arm = id(&pair[1])?;
            f.check(*pair == json!([pair[0], arm]) && arm < arms.len() && seen.insert(tag))?;
            used.insert(arm);
            cases.push((tag, arm));
        }
        f.check(used.len() == arms.len())?;
        let mut targets = Vec::new();
        for arm in arms {
            targets.push(self.fork(&s, block(arm)?, rest)?.target);
        }
        f.check(self.blocks.len() + cases.len() <= 128)?;
        for (i, (tag, arm)) in cases.into_iter().enumerate() {
            let left = s.get(src)?;
            let right = self.emit(s.block, literal(tag as u32));
            let condition = self.emit(
                s.block,
                Op::Compare {
                    ty: WORD,
                    op: Comparison::Equal,
                    left,
                    right,
                },
            );
            let yes = edge(targets[arm], s.args());
            let next = (i + 1 < labels.len()).then(|| self.carry(&s));
            let no = edge(
                next.as_ref().map_or(targets[fallback], |n| n.block),
                s.args(),
            );
            self.blocks[s.block.0].terminator = Terminator::Branch { condition, yes, no };
            if let Some(n) = next {
                s = n
            }
        }
        Ok(())
    }

    fn lower(&mut self, mut s: State, steps: &[&Value]) -> Result<()> {
        if self.blocks.len() > 128 {
            return Err(ACTION.into());
        }
        let f = self.f;
        for (pos, &k) in steps.iter().enumerate() {
            if k.as_object().is_none_or(|m| m.len() != 1) {
                return Err(ACTION.into());
            }
            if let Some(x) = k.get("StorageLive") {
                let i = id(x)?;
                f.check(self.temp(i) && !f.scratch.contains(&i) && s.live.insert(i))?;
            } else if let Some(x) = k.get("StorageDead") {
                let i = id(x)?;
                // A short-circuited arm can retire an uncreated temporary.
                f.check(self.temp(i) && !f.scratch.contains(&i) && s.loan != Some(i))?;
                s.live.remove(&i);
                s.values.remove(&i);
            } else if k.get("Borrowck").is_some() {
                let i = local(&k["Borrowck"]["FakeRead"])?;
                f.check(self.temp(i) && s.values.contains_key(&i) && *k == fake(&f.place(i)))?;
            } else if k.get("Assign").is_some() {
                self.assign(&mut s, k)?
            } else if k.get("Call").is_some() {
                self.call(&mut s, k)?
            } else if let Some(test) = k.get("Switch") {
                if test["data"]["scrutinee"]["Value"].get("Copy").is_some() {
                    return self.char_switch(s, test, &steps[pos + 1..]);
                }
                let i = moved(&test["data"]["scrutinee"]["Value"])?;
                f.check(self.temp(i) && s.loan.is_none())?;
                let condition = s.take(i)?.0;
                let (yes, no) = f.branch(k, i)?;
                let rest = &steps[pos + 1..];
                let yes = self.fork(&s, yes, rest)?;
                let no = self.fork(&s, no, rest)?;
                self.blocks[s.block.0].terminator = Terminator::Branch { condition, yes, no };
                return Ok(());
            } else {
                return Err(ACTION.into());
            }
        }
        f.check(
            s.live.is_empty()
                && s.loan.is_none()
                && s.pending_unit.is_none()
                && f.scratch.iter().all(|i| !s.values.contains_key(i)),
        )?;
        let rest = self.emit(
            s.block,
            Op::StrChar {
                view: s.get(1)?,
                part: CharPart::Rest,
            },
        );
        let mut args = vec![rest, s.get(f.owner)?];
        if let Some(i) = self.index {
            // The only observation of usize is a cast to u32.
            let right = self.emit(s.block, literal(1));
            args.push(self.emit(
                s.block,
                Op::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Wrapping,
                    left: s.get(i)?,
                    right,
                },
            ));
        }
        self.blocks[s.block.0].terminator = Terminator::Jump(edge(self.header, args));
        Ok(())
    }
}
