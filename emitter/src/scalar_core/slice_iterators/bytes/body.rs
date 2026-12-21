//! Keep the source's move/copy choices, tuple projections, storage scopes
//! and unwinds. Only validated body-region numbers are alpha-renamed.
use super::*;
mod filtered;
mod predicate;
pub(super) use predicate::as_bytes;

fn live(n: usize) -> Value {
    json!({"StorageLive":n})
}
fn dead(n: usize) -> Value {
    json!({"StorageDead":n})
}
fn project(p: Value, field: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[p,field]},"ty":ty})
}
fn deref(p: Value, ty: &Value) -> Value {
    project(p, json!("Deref"), ty)
}
fn field(p: Value, n: usize, ty: &Value) -> Value {
    project(p, json!({"Field":[null,n]}), ty)
}
fn moved(p: Value) -> Value {
    json!({"Move":p})
}
fn copy(p: Value, proof: &Value) -> Value {
    json!({"Copy":[p,proof]})
}
fn set(p: Value, rhs: Value) -> Value {
    json!({"Assign":[p,rhs]})
}
fn read(p: Value, rhs: Value) -> Value {
    set(p, json!({"Use":[rhs,"Yes"]}))
}
fn cast(p: Value, input: Value, ty: &Value) -> Value {
    set(
        p,
        json!({"UnaryOp":[{"Cast":{"Scalar":ty["Untagged"]["Scalar"]}},moved(input)]}),
    )
}
fn call(dest: Value, method: &Value, args: &[Value]) -> Value {
    json!({"Call":{"call":{"func":{"Regular":method},"args":args,"safety":"Inherit"},"dest":dest,"on_unwind":null}})
}

fn place_types(v: &Value, locals: &[Value]) -> Option<()> {
    if let Some(n) = v.pointer("/kind/Local") {
        let i = id(n)?;
        (*v == place(i, &locals.get(i)?["ty"])).then_some(())?;
    }
    match v {
        Value::Array(a) => {
            for x in a {
                place_types(x, locals)?;
            }
        }
        Value::Object(o) => {
            for x in o.values() {
                place_types(x, locals)?;
            }
        }
        _ => {}
    }
    Some(())
}

impl Plan<'_> {
    fn context(&self, d: &l::Declaration) -> Option<Context<'_>> {
        Some(Context {
            t: &self.source.translated,
            iter: self.iter,
            option: 0,
            args: 2,
            regions: id(&d.body["Structured"]["bound_body_regions"])?,
            locals: &[],
            counts: &[],
            retired: BTreeSet::new(),
            elements: vec![],
            input: true,
            condition: None,
        })
    }
    fn steps(&self, d: &l::Declaration, types: &[Value], args: usize) -> Option<Vec<Value>> {
        self.steps_with_cleanup(d, types, args, args)
    }
    fn steps_with_cleanup(
        &self,
        d: &l::Declaration,
        types: &[Value],
        args: usize,
        retire: usize,
    ) -> Option<Vec<Value>> {
        let context = self.context(d)?;
        let b = &d.body["Structured"];
        let locals = b["locals"]["locals"].as_array()?;
        if b["locals"]["arg_count"] != args || locals.len() != types.len() {
            return None;
        }
        for (i, (local, ty)) in locals.iter().zip(types).enumerate() {
            if local["index"] != i
                || !local["mutable"].is_boolean()
                || local["borrowck_constraints"] != json!([])
                || local.get("drop_flag_for") != Some(&Value::Null)
                || context.normalized(&local["ty"])? != *ty
            {
                return None;
            }
        }
        let mut steps = vec![];
        for s in b["body"]["statements"].as_array()? {
            let k = s.get("kind")?;
            place_types(k, locals)?;
            let mut step = context.normalized(k)?;
            if let Some(site) = step.get_mut("Call") {
                let tail = site["on_unwind"]["statements"].as_array()?;
                if tail.len() != retire + 1
                    || tail[retire]["kind"] != "UnwindResume"
                    || tail[..retire]
                        .iter()
                        .enumerate()
                        .any(|(i, step)| step["kind"] != dead(retire - i))
                {
                    return None;
                }
                site["on_unwind"] = Value::Null;
            }
            steps.push(step);
        }
        Some(steps)
    }

    fn calls(&self, d: &l::Declaration, start: &Value, apply: &Value) -> Result<(Value, Value)> {
        let context = self.context(d).ok_or(BAD)?;
        context.inherent_for(start, false, &byte()).ok_or(METHOD)?;
        let function_id = id(&start["kind"]["Fun"]).ok_or(METHOD)?;
        if *start != json!({"kind":{"Fun":function_id},"generics":start["generics"]}) {
            return Err(METHOD.into());
        }
        nominals::function(self.source, function_id)?;
        let iter_call = context.normalized(start).ok_or(BAD)?;
        let apply_call = context.normalized(apply).ok_or(BAD)?;
        Ok((iter_call, apply_call))
    }
    pub(super) fn adapter_root(
        &self,
        d: &l::Declaration,
        start: &Value,
        apply: &Value,
        terminal: &Value,
        adapter: usize,
    ) -> Result<()> {
        let (iter_call, adapter_call) = self.calls(d, start, apply)?;
        let terminal_call = self
            .context(d)
            .and_then(|c| c.normalized(terminal))
            .ok_or(BAD)?;
        let bytes = slice(&byte());
        let input = shared(&region(), &bytes);
        let iterator = iter(self.iter, &region(), &byte());
        let owner = closure(self.env, &[region(), region()]);
        let output = adapted(adapter, &iterator, &owner);
        let types = [
            d.signature["output"].clone(),
            input.clone(),
            output,
            iterator,
            input,
            owner.clone(),
        ];
        let l = |n| place(n, &types[n]);
        let metadata = project(l(1), json!("PtrMetadata"), &usize_type());
        let loan = json!({"Ref":{"place":deref(l(1),&bytes),"kind":"Shared","ptr_metadata":{"Read":metadata}}});
        let capture = json!({"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},[]]});
        let expected = vec![
            live(0),
            live(2),
            live(3),
            live(4),
            set(l(4), loan),
            call(l(3), &iter_call, &[moved(l(4))]),
            dead(4),
            live(5),
            set(l(5), capture),
            call(l(2), &adapter_call, &[moved(l(3)), moved(l(5))]),
            dead(5),
            dead(3),
            call(l(0), &terminal_call, &[moved(l(2))]),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if self.steps(d, &types, 1).ok_or(BAD)? != expected {
            return Err(BAD.into());
        }
        Ok(())
    }

    // |&b| b and |b| *b differ by one binding copy. For a wider result
    // the last byte moves into precisely one unsigned scalar cast.
    pub(super) fn map_byte(&self, d: &l::Declaration) -> Result<()> {
        const TEST: &str = "byte map requires a copy with optional unsigned widening";
        let output = self.consumer.result();
        let wide = output != byte();
        let n = d.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(TEST)?
            .len();
        let min = 4 + usize::from(wide);
        if !(min..=min + 1).contains(&n) {
            return Err(TEST.into());
        }
        let env = closure(self.env, &[free(0), free(1)]);
        let receiver = borrow(&region(), &env, "Mut");
        let mut types = vec![
            output.clone(),
            receiver,
            self.bundle(&free(1)),
            shared(&region(), &byte()),
        ];
        types.resize(n, byte());
        let l = |i| place(i, &types[i]);
        let proof = readonly_host_leaf::copy_u8(self.source)?;
        let mut expected = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&types[3])),"No"]})),
        ];
        let mut source = deref(l(3), &byte());
        for i in 4..n {
            expected.extend([live(i), read(l(i), copy(source, &proof))]);
            source = l(i);
        }
        expected.push(if wide {
            cast(l(0), source, &output)
        } else {
            read(l(0), copy(source, &proof))
        });
        expected.extend((1..n).rev().map(dead));
        expected.push(json!("Return"));
        if self.steps(d, &types, 2).ok_or(TEST)? != expected {
            return Err(TEST.into());
        }
        Ok(())
    }

    pub(super) fn fold_root(
        &self,
        d: &l::Declaration,
        start: &Value,
        apply: &Value,
    ) -> Result<u64> {
        let (iter_call, apply_call) = self.calls(d, start, apply)?;
        let narrow = self.consumer == Consumer::Fold(UInt::U32);
        let result = if narrow { 3 } else { 0 };
        let it = if narrow { 4 } else { 3 };
        let (view, state, capture) = (it + 1, it + 2, it + 3);
        let bytes = slice(&byte());
        let input = shared(&region(), &bytes);
        let owner = closure(self.env, &[region(), region(), region()]);
        let mut types = vec![usize_type(), input.clone(), byte()];
        if narrow {
            types.push(word())
        };
        types.extend([
            iter(self.iter, &region(), &byte()),
            input,
            owner.clone(),
            shared(&region(), &byte()),
        ]);
        let l = |i| place(i, &types[i]);
        let actual = self.steps(d, &types, 2).ok_or(BAD)?;
        let initial =
            &actual.get(if narrow { 12 } else { 11 }).ok_or(BAD)?["Call"]["call"]["args"][1];
        let n = initial["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or(BAD)?;
        let width = if narrow { "U32" } else { "Usize" };
        let constant = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":[width,n.to_string()]}},"ty":self.consumer.result()}}});
        let metadata = project(l(1), json!("PtrMetadata"), &usize_type());
        let unit =
            json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":tuple(self.tuple,&[])}}});
        let mut steps = vec![live(0)];
        if narrow {
            steps.push(live(result));
        }
        steps.extend([
            live(it),live(view),
            set(l(view), json!({"Ref":{"place":deref(l(1),&bytes),"kind":"Shared","ptr_metadata":{"Read":metadata}}})),
            call(l(it),&iter_call,&[moved(l(view))]),dead(view),
            live(state),live(capture),
            set(l(capture),json!({"Ref":{"place":l(2),"kind":"Shared","ptr_metadata":unit}})),
            set(l(state),json!({"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},[moved(l(capture))]]})),
            dead(capture),
            call(l(result),&apply_call,&[moved(l(it)),constant,moved(l(state))]),dead(state),dead(it),
        ]);
        if narrow {
            steps.extend([cast(l(0), l(result), &usize_type()), dead(result)]);
        }
        steps.extend([dead(2), dead(1), json!("Return")]);
        if actual != steps || narrow && n > u32::MAX as u64 {
            return Err(BAD.into());
        }
        Ok(n)
    }

    pub(super) fn fold_predicate(&self, d: &l::Declaration) -> Result<Comparison> {
        let acc = self.consumer.result();
        let arg = shared(&region(), &byte());
        let env = closure(self.env, &[free(0), free(1), free(2)]);
        let receiver = borrow(&region(), &env, "Mut");
        let types = [
            acc.clone(),
            receiver,
            self.bundle(&free(1)),
            acc.clone(),
            arg.clone(),
            acc.clone(),
            acc.clone(),
            boolean(),
            byte(),
            byte(),
            acc.clone(),
        ];
        let actual = self.steps(d, &types, 2).ok_or(BODY)?;
        let relation = &actual.get(14).ok_or(BODY)?["Assign"][1]["BinaryOp"][0];
        let predicate = comparison(relation).ok_or(BODY)?;
        let l = |i| place(i, &types[i]);
        let count = if self.consumer == Consumer::Fold(UInt::U32) {
            readonly_host_leaf::copy_u32(self.source)?
        } else {
            readonly_host_leaf::copy_usize(self.source)?
        };
        let byte_copy = readonly_host_leaf::copy_u8(self.source)?;
        let captured = field(deref(l(1), &env), 0, &arg);
        let expected = [
            live(0),
            live(3),
            live(4),
            live(10),
            set(l(3), json!({"Use":[moved(field(l(2),0,&acc)),"No"]})),
            set(l(4), json!({"Use":[moved(field(l(2),1,&arg)),"No"]})),
            live(5),
            read(l(5), copy(l(3), &count)),
            live(6),
            live(7),
            live(8),
            read(l(8), copy(deref(l(4), &byte()), &byte_copy)),
            live(9),
            read(l(9), copy(deref(captured, &byte()), &byte_copy)),
            set(l(7), json!({"BinaryOp":[relation,moved(l(8)),moved(l(9))]})),
            dead(9),
            dead(8),
            cast(l(6), l(7), &acc),
            dead(7),
            set(
                l(10),
                json!({"BinaryOp":[{"Add":"Panic"},copy(l(5),&count),copy(l(6),&count)]}),
            ),
            read(l(0), moved(l(10))),
            dead(6),
            dead(5),
            dead(10),
            dead(4),
            dead(3),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if actual != expected {
            return Err(BODY.into());
        }
        Ok(predicate)
    }
}

fn comparison(relation: &Value) -> Option<Comparison> {
    Some(match relation.as_str() {
        Some("Eq") => Comparison::Equal,
        Some("Ne") => Comparison::NotEqual,
        Some("Lt") => Comparison::Less,
        Some("Le") => Comparison::LessEqual,
        Some("Gt") => Comparison::Greater,
        Some("Ge") => Comparison::GreaterEqual,
        _ => return None,
    })
}
