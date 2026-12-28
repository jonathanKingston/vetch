//! Closed loops over a fresh, nonescaping Vec<u32>. The recognizer checks
//! the original Charon schedule, including all exceptional
//! exits, before eliminating a private loan or an unobservable stack.
use super::*;
use core_ir::{self as c, Arithmetic};
mod drain;
mod lower;
mod populate;

const BAD: &str = "unsupported private word vector loop";

fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|i| i.try_into().ok())
        .ok_or_else(|| BAD.into())
}

fn target(step: &Value) -> Result<usize> {
    id(&step["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])
}

fn constant(n: u32) -> Value {
    json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word()}}})
}

fn number(op: &Value) -> Result<u32> {
    let n = op["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse().ok())
        .ok_or(BAD)?;
    if *op != constant(n) {
        return Err(BAD.into());
    }
    Ok(n)
}

fn binary(step: &Value, dest: Value, left: Value, right: Value) -> Result<Arithmetic> {
    let kind = &step["Assign"][1]["BinaryOp"][0];
    let op = match kind {
        k if k == &json!({"Add":"Panic"}) => Arithmetic::Add,
        k if k == &json!({"Sub":"Panic"}) => Arithmetic::Sub,
        k if k == &json!({"Mul":"Panic"}) => Arithmetic::Mul,
        _ => return Err(BAD.into()),
    };
    if *step != json!({"Assign":[dest,{"BinaryOp":[kind,left,right]}]}) {
        return Err(BAD.into());
    }
    Ok(op)
}

fn assigned(to: Value, operand: Value) -> Value {
    json!({"Assign":[to,{"Use":[operand,"Yes"]}]})
}

fn moved(place: Value) -> Value {
    json!({"Move":place})
}

fn deref(place: Value) -> Value {
    json!({"kind":{"Projection":[place,"Deref"]},"ty":place["ty"]["Untagged"]["Ref"][1]})
}

fn mutable(ty: &Value, region: usize) -> Value {
    loan(ty, json!({"Body":region}), "Mut")
}

fn exact(steps: &[&Value], expected: &[Value]) -> Result<()> {
    if steps.iter().copied().ne(expected) {
        return Err(BAD.into());
    }
    Ok(())
}

/// A selection hint only. Each selected body is validated in full below.
pub(crate) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(params) = d.signature["inputs"].as_array() else {
        return false;
    };
    if params.is_empty() || !params.iter().all(|p| p == &word()) {
        return false;
    }
    let Ok(steps) = kinds(&d.body["Structured"]["body"]) else {
        return false;
    };
    let Some(first) = steps.iter().find(|s| s.get("Call").is_some()) else {
        return false;
    };
    let method = |step: &Value| {
        step.get("Call")?;
        source
            .translated
            .fun_decls
            .get(target(step).ok()?)?
            .as_ref()
    };
    if !method(first).is_some_and(|f| f.item_meta.diagnostic_item == "vec_new") {
        return false;
    }
    // A private vector can be live across an iterator call even when no
    // element borrow is needed. The push validator checks the complete
    // evaluation and unwind schedule of a computed argument.
    let returned = params.len() == 1
        && first["Call"]["dest"]["ty"] == d.signature["output"]
        && d.signature["output"]["Untagged"]["Adt"]["generics"]["types"][0] == word();
    let needs_owner = |step: &&Value| {
        let loan = &step["Call"]["dest"]["ty"]["Untagged"]["Ref"];
        (loan[2] == "Mut" && loan[1] == word())
            || method(step).is_some_and(|f| f.item_meta.diagnostic_item == "vec_pop")
    };
    steps.iter().filter_map(|s| s.get("Loop")).any(|body| {
        kinds(body).is_ok_and(|items| {
            let calls = |name| {
                items.iter().any(|s| {
                    method(s).is_some_and(|f| {
                        f.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
                    })
                })
            };
            items.iter().any(needs_owner) || (returned && calls("next") && calls("push"))
        })
    })
}

struct Loop<'a> {
    source: &'a l::Source,
    intrinsics: &'a Intrinsics,
    types: Vec<Value>,
    owner: usize,
    retired: Vec<Value>,
    drop_region: usize,
    option: usize,
    copy: Value,
    unit: Value,
}

pub(crate) fn lower(
    source: &l::Source,
    intrinsics: &Intrinsics,
    d: &l::Declaration,
) -> Result<c::Function> {
    let b = &d.body["Structured"];
    let steps = kinds(&b["body"])?;
    let args = d.signature["inputs"].as_array().ok_or(BAD)?.len();
    if b["locals"]["arg_count"] != args || !candidate(source, d) {
        return Err(BAD.into());
    }
    let option = l::option_schema::identify(source)?.ok_or(BAD)?;
    let v = vector(intrinsics.vector.ok_or(BAD)?, word());
    let unit = json!({"Untagged":{"Adt":{"id":0,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":"Tuple"}}});
    if !canonical_unit(source, &unit) {
        return Err(BAD.into());
    }
    let mut plan = Loop {
        source,
        intrinsics,
        types: vec![],
        owner: args + 1,
        retired: (1..=args).rev().map(dead).collect(),
        drop_region: 0,
        option,
        copy: readonly_host_leaf::copy_u32(source)?,
        unit,
    };
    let opt = vector(option, word());
    if d.signature["output"] == v {
        plan.populate(d, &steps, &v, &opt)
    } else {
        plan.drain(d, &steps, &v, &opt)
    }
}

impl Loop<'_> {
    fn local(&self, i: usize) -> Value {
        slot(i, &self.types[i])
    }

    fn release(&self, step: &Value, region: usize, unwind: bool) -> Result<()> {
        let drop = &step["Drop"];
        let ptr = &drop["fn_ptr"];
        let place = self.local(self.owner);
        if *step
            != json!({"Drop":{"place":place,"fn_ptr":ptr,"kind":"Conditional","on_unwind":drop["on_unwind"]}})
            || ptr["generics"]["regions"] != json!([{"Body":region}])
            || !self.intrinsics.validate_drop_metadata(
                &serde_json::from_value(place).map_err(|_| CLEANUP)?,
                ptr,
                &drop["kind"],
            )?
        {
            return Err(CLEANUP.into());
        }
        let mut tail = self.retired.clone();
        tail.push(if unwind {
            let panic = self.intrinsics.panic_in_cleanup.ok_or(CLEANUP)?;
            json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]})
        } else {json!("UnwindResume")});
        exact(&kinds(&drop["on_unwind"])?, &tail)
    }

    /// Check the call envelope, its exact local moves, and both destructor
    /// paths. The caller supplies or checks the method-specific generics.
    fn call(
        &self,
        step: &Value,
        dest: usize,
        inputs: &[usize],
        region: Option<usize>,
    ) -> Result<l::CallStatement> {
        let c = &step["Call"];
        let regular = &c["call"]["func"]["Regular"];
        let g = &regular["generics"];
        let regions: Vec<_> = region.into_iter().map(|n| json!({"Body":n})).collect();
        let args: Vec<_> = inputs.iter().map(|&n| moved(self.local(n))).collect();
        if g["regions"] != json!(regions)
            || *step
                != json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":target(step)?},"generics":g}},
                "args":args,"safety":"Inherit"},"dest":self.local(dest),"on_unwind":c["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        let cleanup = kinds(&c["on_unwind"])?;
        let retired = if dest == self.owner {
            &cleanup[..]
        } else {
            let (release, tail) = cleanup.split_first().ok_or(CLEANUP)?;
            self.release(release, self.drop_region, true)?;
            tail
        };
        let mut expected = self.retired.clone();
        expected.push(json!("UnwindResume"));
        exact(retired, &expected)?;
        serde_json::from_value(c.clone()).map_err(|_| CALL.into())
    }

    fn construct(&self, step: &Value) -> Result<()> {
        let call = self.call(step, self.owner, &[], None)?;
        if !self.intrinsics.matches_new_call(&call)? {
            return Err(CALL.into());
        }
        Ok(())
    }

    fn push(&self, steps: &[&Value], first: usize, source: usize, region: usize) -> Result<()> {
        let receiver = first + 1;
        let value = first + 2;
        let call = *steps.get(5).ok_or(CALL)?;
        if !self.intrinsics.validate_returned_push(&self.call(
            call,
            first,
            &[receiver, value],
            Some(region),
        )?)? {
            return Err(CALL.into());
        }
        exact(
            steps,
            &[
                live(first),
                live(receiver),
                borrowed(
                    self.local(receiver),
                    self.local(self.owner),
                    "TwoPhaseMut",
                    &self.unit,
                ),
                live(value),
                copied(self.local(value), self.local(source), &self.copy),
                call.clone(),
                dead(value),
                dead(receiver),
                dead(first),
            ],
        )
    }

    fn pop(&self, steps: &[&Value], dest: usize, region: usize) -> Result<()> {
        let receiver = dest + 1;
        let call = *steps.get(3).ok_or(CALL)?;
        self.call(call, dest, &[receiver], Some(region))?;
        if call["Call"]["call"]["func"]
            != pop::function(
                self.source,
                self.intrinsics,
                &call["Call"],
                &word(),
                self.option,
                region,
            )?
        {
            return Err(CALL.into());
        }
        exact(
            steps,
            &[
                live(dest),
                live(receiver),
                borrowed(
                    self.local(receiver),
                    self.local(self.owner),
                    "TwoPhaseMut",
                    &self.unit,
                ),
                call.clone(),
                dead(receiver),
            ],
        )
    }

    fn switch(
        &self,
        step: &Value,
        scrutinee: usize,
        arms: [Vec<Value>; 2],
        some_first: bool,
    ) -> Result<()> {
        let branches = &step["Switch"]["branches"];
        let [a, b] = branches.as_array().ok_or(BAD)?.as_slice() else {
            return Err(BAD.into());
        };
        let tag = |n: usize| {
            json!({"Untagged":{"kind":{"Discriminant":[self.types[scrutinee]["Untagged"]["Adt"],n]},
            "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}})
        };
        let (cases, fallback) = if some_first {
            (json!([[tag(1), 0]]), json!(1))
        } else {
            (json!([[tag(0), 0], [tag(1), 1]]), Value::Null)
        };
        if *step
            != json!({"Switch":{"data":{"scrutinee":{"Discriminant":self.local(scrutinee)},
            "branches":cases,"fallback":fallback},"branches":branches}})
        {
            return Err(BAD.into());
        }
        exact(&kinds(a)?, &arms[0])?;
        exact(&kinds(b)?, &arms[1])
    }

    fn payload(&self, dest: usize, scrutinee: usize) -> Value {
        let place =
            json!({"kind":{"Projection":[self.local(scrutinee),{"Field":[1,0]}]},"ty":word()});
        copied(self.local(dest), place, &self.copy)
    }
}
