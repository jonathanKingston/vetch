//! A short-circuit chain borrows its fresh Iter exactly once. A captured
//! scalar is immutable, and no reference crosses the end of this call.
use super::*;
use crate::scalar_core::byte_slices;

mod ascii;
mod outside;
mod pair;
const TEST: &str = "byte iterator requires an immutable comparison predicate";

pub(in crate::scalar_core::slice_iterators::bytes) fn as_bytes(
    source: &l::Source,
    view: &Value,
) -> Result<usize> {
    let n = id(&view["kind"]["Fun"]).ok_or(BAD)?;
    nominals::function(source, n)?;
    match byte_slices::identify(source)?.remove(&n).ok_or(BAD)?? {
        byte_slices::Intrinsic::AsBytes(index) => Ok(index),
        _ => Err(BAD.into()),
    }
}

fn byte_literal(operand: &Value) -> Result<u8> {
    operand["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<u8>().ok())
        .ok_or_else(|| TEST.into())
}

fn reborrow(dest: Value, from: Value, ty: &Value) -> Value {
    let metadata = project(from.clone(), json!("PtrMetadata"), &usize_type());
    set(
        dest,
        json!({"Ref":{"place":deref(from,ty),"kind":"Shared","ptr_metadata":{"Read":metadata}}}),
    )
}

// Keep each arm's operations, dropping only source annotations.
fn arm(block: &Value) -> Option<Vec<Value>> {
    if block
        .as_object()?
        .keys()
        .any(|k| !matches!(k.as_str(), "id" | "span" | "statements"))
    {
        return None;
    }
    block["statements"]
        .as_array()?
        .iter()
        .map(|step| {
            if step
                .as_object()?
                .keys()
                .any(|k| !matches!(k.as_str(), "id" | "span" | "comments_before" | "kind"))
            {
                return None;
            }
            step.get("kind").cloned()
        })
        .collect()
}

fn normalize_switch(actual: &mut [Value], index: usize) -> Result<()> {
    let arms = actual
        .get_mut(index)
        .and_then(|s| s.pointer_mut("/Switch/branches"))
        .and_then(Value::as_array_mut)
        .ok_or(TEST)?;
    let [pass, fail] = arms.as_mut_slice() else {
        return Err(TEST.into());
    };
    *pass = Value::Array(arm(pass).ok_or(TEST)?);
    *fail = Value::Array(arm(fail).ok_or(TEST)?);
    Ok(())
}

impl Plan<'_> {
    pub(in crate::scalar_core::slice_iterators::bytes) fn short_root(
        &self,
        d: &l::Declaration,
        text_call: Option<&Value>,
        start: &Value,
        adapter: Option<&Value>,
        apply: &Value,
    ) -> Result<()> {
        let (iter_call, apply_call) = self.calls(d, start, apply)?;
        let bytes = slice(&byte());
        let input = shared(&region(), &self.input_type());
        let mut types = vec![self.consumer.short_output()];
        types.extend(self.parameters(&region()));
        let (data, capture) = if self.consumer.needle_first() {
            (1 + self.capture.count(), 1)
        } else {
            (1, 2)
        };
        let receiver = types.len();
        let it = receiver + 1;
        let base = iter(self.iter, &region(), &byte());
        let iterator = self
            .copied
            .map_or_else(|| base.clone(), |n| nominal(n, &base));
        types.extend([borrow(&region(), &iterator, "Mut"), iterator]);
        if adapter.is_some() {
            types.push(base);
        }
        let view = types.len();
        types.push(shared(&region(), &bytes));
        if text_call.is_some() {
            types.extend([shared(&region(), &bytes), input]);
        }
        let state = types.len();
        let owner = closure(self.env, &vec![region(); self.region_count()]);
        types.push(owner.clone());
        if let Some(capture) = self.capture.ty() {
            types.extend(std::iter::repeat_n(
                shared(&region(), &capture),
                self.capture.count(),
            ));
        }
        let l = |i| place(i, &types[i]);
        let actual = self.steps(d, &types, receiver - 1).ok_or(BAD)?;
        let mut steps = vec![live(0)];
        steps.extend((receiver..=view).map(live));
        if let Some(method) = text_call {
            let n = id(&method["kind"]["Fun"]).ok_or(BAD)?;
            let text = view + 2;
            let result = view + 1;
            let target = json!({"kind":{"Fun":n},"generics":lifetimes(&[region()])});
            steps.extend([
                live(result),
                live(text),
                reborrow(l(text), l(data), &self.input_type()),
                call(l(result), &target, &[moved(l(text))]),
                reborrow(l(view), l(result), &bytes),
                dead(text),
            ]);
        } else {
            steps.push(reborrow(l(view), l(data), &bytes));
        }
        let unit =
            json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":tuple(self.tuple,&[])}}});
        steps.push(call(l(view - 1), &iter_call, &[moved(l(view))]));
        if let Some(method) = adapter {
            let method = self
                .context(d)
                .and_then(|c| c.normalized(method))
                .ok_or(BAD)?;
            steps.extend([dead(view), call(l(it), &method, &[moved(l(it + 1))])]);
        }
        steps.extend([
            set(
                l(receiver),
                json!({"Ref":{"place":l(it),"kind":"TwoPhaseMut","ptr_metadata":unit}}),
            ),
            dead(it + 1),
            live(state),
        ]);
        let mut fields = Vec::new();
        for i in 0..self.capture.count() {
            let slot = state + 1 + i;
            steps.extend([
                live(slot),
                set(
                    l(slot),
                    json!({"Ref":{"place":l(capture+i),"kind":"Shared","ptr_metadata":unit}}),
                ),
            ]);
            fields.push(moved(l(slot)));
        }
        steps.push(set(
            l(state),
            json!({"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},fields]}),
        ));
        steps.extend((1..=fields.len()).rev().map(|i| dead(state + i)));
        steps.extend([
            call(l(0), &apply_call, &[moved(l(receiver)), moved(l(state))]),
            dead(state),
        ]);
        if text_call.is_some() {
            steps.push(dead(view + 1));
        }
        steps.extend((1..=it).rev().map(dead));
        steps.push(json!("Return"));
        if actual != steps {
            return Err(BAD.into());
        }
        Ok(())
    }

    pub(in crate::scalar_core::slice_iterators::bytes) fn short_predicate(
        &self,
        d: &l::Declaration,
    ) -> Result<Predicate> {
        let env = closure(
            self.env,
            &(0..self.region_count()).map(free).collect::<Vec<_>>(),
        );
        let receiver = borrow(&region(), &env, "Mut");
        let item = if self.copied.is_some() {
            byte()
        } else {
            shared(&region(), &byte())
        };
        let mut types = vec![boolean(), receiver, self.bundle(&free(1)), item.clone()];
        let statements = d.body["Structured"]["body"]["statements"]
            .as_array()
            .ok_or(TEST)?;
        if matches!(self.consumer, Consumer::Position { .. })
            && self.capture == Capture::None
            && statements.iter().any(|s| s["kind"].get("Switch").is_some())
        {
            return self.outside(d, types);
        }
        let extra = match self.capture {
            Capture::None => 0,
            Capture::Byte => 1,
            Capture::BytePair => return self.either_byte(d, types, &env),
            Capture::Word | Capture::Char => 2,
        };
        if statements.iter().any(|s| s["kind"].get("Call").is_some()) {
            return self.ascii(d, types);
        }
        types.push(byte());
        // |&b| b ... introduces one copy of the destructured byte.
        // |b| *b ... reads the same argument directly.
        let rows = d.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(TEST)?;
        let destructured = self.copied.is_none() && rows.len() == types.len() + extra + 1;
        if destructured {
            types.push(byte());
        }
        let left = types.len() - 1;
        if extra > 0 {
            types.push(byte());
        }
        if extra == 2 {
            types.push(self.capture.ty().ok_or(TEST)?);
        }
        let actual = self.steps(d, &types, 2).ok_or(TEST)?;
        let l = |i| place(i, &types[i]);
        let proof = readonly_host_leaf::copy_u8(self.source)?;
        let value = if self.copied.is_some() {
            l(3)
        } else {
            deref(l(3), &byte())
        };
        let mut steps = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&item)),"No"]})),
            live(4),
            read(l(4), copy(value, &proof)),
        ];
        if destructured {
            steps.extend([live(5), read(l(5), copy(l(4), &proof))]);
        }
        let right = left + 1;
        if let Some(captured) = self.capture.ty() {
            let evidence = match self.capture {
                Capture::Word => readonly_host_leaf::copy_u32(self.source)?,
                Capture::Char => readonly_host_leaf::copy_char(self.source)?,
                _ => proof,
            };
            let bound = shared(&region(), &captured);
            let value = deref(field(deref(l(1), &env), 0, &bound), &captured);
            steps.push(live(right));
            if extra == 2 {
                steps.push(live(right + 1));
            }
            steps.push(read(l(left + extra), copy(value, &evidence)));
            if extra == 2 {
                steps.extend([cast(l(right), l(right + 1), &byte()), dead(right + 1)]);
            }
        }
        let op = &actual.get(steps.len()).ok_or(TEST)?["Assign"][1]["BinaryOp"];
        let relation = comparison(&op[0]).ok_or(TEST)?;
        let (operand, literal) = if self.capture == Capture::None {
            let n = byte_literal(&op[2])?;
            (json!({"Const":int("U8",usize::from(n))}), Some(n))
        } else {
            (moved(l(right)), None)
        };
        steps.push(set(
            l(0),
            json!({"BinaryOp":[op[0],moved(l(left)),operand]}),
        ));
        steps.extend((1..=left + usize::from(extra != 0)).rev().map(dead));
        steps.push(json!("Return"));
        if actual != steps {
            return Err(TEST.into());
        }
        Ok(match literal {
            Some(n) => Predicate::Literal(relation, n),
            None => Predicate::Capture(relation),
        })
    }
}
