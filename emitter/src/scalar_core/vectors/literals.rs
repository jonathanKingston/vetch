//! Fresh, unhosted vec! constructors. Only captured integer operands may
//! reach the standard boxed-slice conversion or primitive Clone operation.
//! Check the complete source schedule before erasing allocation temporaries.
mod provenance;
use super::{Intrinsics, Result, l, vector};
use crate::scalar_core::{
    RecordContext, c, dispatch_prefix::nominals, readonly_host_leaf, word_methods::Method,
};
use serde_json::{Value, json};

const BAD: &str = "invalid primitive Vec constructor, allocation or cleanup";

fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|i| i.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn args(types: &[&Value]) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn boxed_ty(id: usize, inner: &Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(&[inner]),"builtin":"Box"}}})
}
fn uint(w: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":w}}}})
}
fn size() -> Value {
    uint("Usize")
}
fn integer(w: &str, n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[w,n.to_string()]}},"ty":uint(w)}})
}
fn kind(ty: &Value) -> Result<c::UInt> {
    if ty == &uint("U8") {
        Ok(c::UInt::U8)
    } else if ty == &uint("U32") {
        Ok(c::UInt::U32)
    } else {
        Err(BAD.into())
    }
}
fn place(i: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":i},"ty":ty})
}
fn moved(i: usize, ty: &Value) -> Value {
    json!({"Move":place(i,ty)})
}
fn live(i: usize) -> Value {
    json!({"StorageLive":i})
}
fn dead(i: usize) -> Value {
    json!({"StorageDead":i})
}
fn kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .map(|s| s.get("kind").ok_or_else(|| BAD.into()))
        .collect()
}
fn call_id(step: &Value) -> Result<usize> {
    index(&step["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])
}
fn call(
    step: &Value,
    generics: Value,
    operands: Value,
    dest: Value,
    cleanup: &[Value],
) -> Result<()> {
    let on_unwind = &step["Call"]["on_unwind"];
    if *step
        != json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":call_id(step)?},"generics":generics}},
        "args":operands,"safety":"Inherit"},"dest":dest,"on_unwind":on_unwind}})
        || kinds(on_unwind)?.into_iter().ne(cleanup)
    {
        return Err(BAD.into());
    }
    Ok(())
}

/// The non-allocating prefix permits copies, casts and wrapping word methods.
/// A usize count must be an exact widening of a captured u32, or an in-range
/// constant. No allocation sees a signed or truncated dynamic length.
struct Captures<'a> {
    source: &'a l::Source,
    records: &'a RecordContext<'a>,
    parameters: &'a [Value],
    slots: &'a [Value],
    values: Vec<Option<c::ValueId>>,
    active: Vec<bool>,
    instructions: Vec<c::Instruction>,
}

impl Captures<'_> {
    fn push(&mut self, operation: c::Operation) -> c::ValueId {
        let result = c::ValueId(self.parameters.len() + self.instructions.len());
        self.instructions.push(c::Instruction { result, operation });
        result
    }
    fn scalar(&mut self, operand: &Value, ty: &Value) -> Result<c::ValueId> {
        if let Some(p) = operand.get("Move") {
            let n = index(&p["kind"]["Local"])?;
            if n <= self.parameters.len()
                || !self.active.get(n).copied().unwrap_or(false)
                || self.slots[n]["ty"] != *ty
                || *operand != moved(n, ty)
            {
                return Err(BAD.into());
            }
            return self.values[n].take().ok_or_else(|| BAD.into());
        }
        if let Some(copy) = operand.get("Copy") {
            let n = index(&copy[0]["kind"]["Local"])?;
            let witness = match kind(ty)? {
                c::UInt::U8 => readonly_host_leaf::copy_u8(self.source)?,
                c::UInt::U32 => readonly_host_leaf::copy_u32(self.source)?,
                _ => return Err(BAD.into()),
            };
            if n == 0
                || n > self.parameters.len()
                || *ty != self.parameters[n - 1]
                || *operand != json!({"Copy":[place(n,ty),witness]})
            {
                return Err(BAD.into());
            }
            return Ok(c::ValueId(n - 1));
        }
        let n = operand["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or(BAD)?;
        let (width, word) = if *ty == size() {
            ("Usize", c::UInt::U32)
        } else if *ty == uint("U8") && n <= 255 {
            ("U8", c::UInt::U8)
        } else if *ty == uint("U32") {
            ("U32", c::UInt::U32)
        } else {
            return Err(BAD.into());
        };
        if *operand != json!({"Const":integer(width,n as usize)}) {
            return Err(BAD.into());
        }
        Ok(self.push(c::Operation::Literal(c::Value::UInt {
            ty: word,
            value: n.into(),
        })))
    }

    fn wrapping(&mut self, step: &Value, first: usize, next: usize) -> Result<()> {
        let invoke = &step["Call"];
        let n = index(&invoke["dest"]["kind"]["Local"])?;
        let word = uint("U32");
        if !(first..next).contains(&n)
            || !self.active[n]
            || self.values[n].is_some()
            || self.slots[n]["ty"] != word
        {
            return Err(BAD.into());
        }
        let decoded = serde_json::from_value(invoke.clone()).map_err(|_| BAD)?;
        let Some((method @ (Method::Wrap(_) | Method::Shift(_)), c::Type::UInt(c::UInt::U32))) =
            self.records.word_method(&decoded)?
        else {
            return Err(BAD.into());
        };
        let operands = &invoke["call"]["args"];
        let mut unwind: Vec<_> = (1..=self.parameters.len()).rev().map(dead).collect();
        unwind.push(json!("UnwindResume"));
        call(step, args(&[]), operands.clone(), place(n, &word), &unwind)?;
        let left = self.scalar(&operands[0], &word)?;
        let right = self.scalar(&operands[1], &word)?;
        let operation =
            method.binary(c::Type::UInt(c::UInt::U32), left, right, |op| self.push(op))?;
        self.values[n] = Some(self.push(operation));
        Ok(())
    }

    fn prefix(&mut self, steps: &[&Value], first: usize, limit: usize) -> Result<()> {
        let mut next = first;
        for step in steps {
            if next < limit && **step == live(next) {
                self.active[next] = true;
                next += 1;
                continue;
            }
            if let Some(dead) = step.get("StorageDead") {
                let n = index(dead)?;
                if !(first..next).contains(&n)
                    || !self.active[n]
                    || self.values[n].is_some()
                    || **step != json!({"StorageDead":n})
                {
                    return Err(BAD.into());
                }
                self.active[n] = false;
                continue;
            }
            if step.get("Call").is_some() {
                self.wrapping(step, first, next)?;
                continue;
            }
            let assignment = &step["Assign"];
            let n = index(&assignment[0]["kind"]["Local"])?;
            if !(first..next).contains(&n) || !self.active[n] || self.values[n].is_some() {
                return Err(BAD.into());
            }
            let ty = &self.slots[n]["ty"];
            let rhs = &assignment[1];
            if **step != json!({"Assign":[place(n,ty),rhs]}) {
                return Err(BAD.into());
            }
            let value = if let Some(use_) = rhs.get("Use") {
                if *rhs != json!({"Use":[use_[0],"Yes"]}) {
                    return Err(BAD.into());
                }
                self.scalar(&use_[0], ty)?
            } else {
                let op = &rhs["UnaryOp"][1];
                if *rhs != json!({"UnaryOp":[{"Cast":ty["Untagged"]},op]}) {
                    return Err(BAD.into());
                }
                let from = &op["Move"]["ty"];
                let source = kind(from)?;
                let value = self.scalar(op, from)?;
                if *ty == size() && source == c::UInt::U32 {
                    value
                } else {
                    self.push(c::Operation::Cast {
                        value,
                        target: kind(ty)?,
                    })
                }
            };
            self.values[n] = Some(value);
        }
        if next != limit {
            return Err(BAD.into());
        }
        Ok(())
    }

    fn finish(&self, range: std::ops::Range<usize>) -> Result<Vec<Value>> {
        if range.clone().any(|n| self.values[n].is_some()) {
            return Err(BAD.into());
        }
        Ok(range.rev().filter(|&n| self.active[n]).map(dead).collect())
    }

    fn repeat(
        &mut self,
        steps: &[&Value],
        vector_id: usize,
        element: &Value,
        output: &Value,
    ) -> Result<c::Operation> {
        let pos = steps
            .iter()
            .rposition(|s| s.get("Call").is_some())
            .ok_or(BAD)?;
        let first = self.parameters.len() + 1;
        self.prefix(steps.get(1..pos).ok_or(BAD)?, first, self.slots.len())?;
        let invoke = steps[pos];
        let operands = &invoke["Call"]["call"]["args"];
        let value = self.scalar(&operands[0], element)?;
        let count = self.scalar(&operands[1], &size())?;
        let mut unwind = (1..first).rev().map(dead).collect::<Vec<_>>();
        unwind.push(json!("UnwindResume"));
        call(
            invoke,
            provenance::repeat(self.source, vector_id, call_id(invoke)?, element)?,
            json!([operands[0], operands[1]]),
            place(0, output),
            &unwind,
        )?;
        let mut tail = self.finish(first..self.slots.len())?;
        tail.extend((1..first).rev().map(dead));
        tail.push(json!("Return"));
        if steps[pos + 1..].iter().copied().ne(&tail) {
            return Err(BAD.into());
        }
        Ok(c::Operation::VectorRepeat {
            element: kind(element)?,
            value,
            count,
        })
    }

    fn list(
        &mut self,
        steps: &[&Value],
        metadata: &Intrinsics,
        vector_id: usize,
        element: &Value,
        output: &Value,
    ) -> Result<c::Operation> {
        let aggregate = steps
            .iter()
            .position(|s| s["Assign"][1]["Aggregate"].is_array())
            .ok_or(BAD)?;
        let holder = self.parameters.len() + 1;
        let result = self.slots.len().checked_sub(5).ok_or(BAD)?;
        if holder >= result || aggregate < 3 || *steps[1] != live(holder) {
            return Err(BAD.into());
        }
        let [boxed, unsized_local, array, allocated] =
            [result + 1, result + 2, result + 3, result + 4];
        self.prefix(&steps[2..aggregate - 1], holder + 1, result)?;
        let items = steps[aggregate]["Assign"][1]["Aggregate"][1]
            .as_array()
            .ok_or(BAD)?;
        let len = items.len();
        if len == 0 || len > u32::MAX as usize {
            return Err(BAD.into());
        }
        let length = integer("Usize", len);
        let shape = json!({"Array":[element,length,null]});
        let array_ty = json!({"Untagged":shape});
        if *steps[aggregate - 1] != live(array)
            || *steps[aggregate]
                != json!({"Assign":[place(array,&array_ty),{"Aggregate":[shape,items]}]})
        {
            return Err(BAD.into());
        }
        let values = items
            .iter()
            .map(|op| self.scalar(op, element))
            .collect::<Result<Vec<_>>>()?;
        let mut prefix = self.finish(holder + 1..result)?;
        prefix.push(live(allocated));
        let offset = aggregate + 1;
        let rest = steps.get(offset + prefix.len()..).ok_or(BAD)?;
        if steps[offset..offset + prefix.len()]
            .iter()
            .copied()
            .ne(&prefix)
        {
            return Err(BAD.into());
        }
        let [new, _, _, _, _, _, _, _, into, tail @ ..] = rest else {
            return Err(BAD.into());
        };
        let allocation = provenance::list(self.source, vector_id, call_id(new)?, call_id(into)?)?;
        let temp = vector(allocation.uninit, array_ty.clone());
        let holder_ty = boxed_ty(allocation.boxed, &temp);
        let boxed_ty_array = boxed_ty(allocation.boxed, &array_ty);
        let slice = boxed_ty(
            allocation.boxed,
            &json!({"Untagged":{"Slice":[element,null]}}),
        );
        if self.slots[holder]["ty"] != holder_ty
            || self.slots[result..].iter().map(|v| &v["ty"]).ne([
                output,
                &boxed_ty_array,
                &slice,
                &array_ty,
                &boxed_ty_array,
            ])
        {
            return Err(BAD.into());
        }
        let allocator = json!({"Untagged":{"Adt":{"id":metadata.global_allocator.ok_or(BAD)?,
            "generics":args(&[]),"builtin":null}}});
        let mut retired = (1..holder).rev().map(dead).collect::<Vec<_>>();
        retired.push(dead(result));
        // The MaybeUninit holder is never initialized. The only cleanup
        // is its conditional drop, on both exceptional allocation edges.
        for (step, creating) in [(new, true), (into, false)] {
            let cleanup = kinds(&step["Call"]["on_unwind"])?;
            let drop = cleanup.get(if creating { 0 } else { 2 }).ok_or(BAD)?;
            let unwind = &drop["Drop"]["on_unwind"];
            let mut termination = retired.clone();
            termination.push(json!({"UnwindTerminate":["InCleanup",{"id":metadata.panic_in_cleanup.ok_or(BAD)?,"generics":args(&[])}]}));
            if kinds(unwind)?.into_iter().ne(&termination) {
                return Err(BAD.into());
            }
            let mut expected = if creating {
                vec![]
            } else {
                vec![dead(unsized_local), dead(boxed)]
            };
            expected.push(json!({"Drop":{"place":place(holder,&holder_ty),"kind":"Conditional",
                "fn_ptr":{"kind":{"Fun":allocation.drop},"generics":{"regions":[{"Body":1}],
                    "types":[temp,allocator],"const_generics":[],"trait_refs":[]}},"on_unwind":unwind}}));
            expected.extend(retired.clone());
            expected.push(json!("UnwindResume"));
            if creating {
                call(
                    step,
                    args(&[&array_ty]),
                    json!([moved(array, &array_ty)]),
                    place(allocated, &boxed_ty_array),
                    &expected,
                )?;
            } else {
                call(
                    step,
                    args(&[element, &allocator]),
                    json!([moved(unsized_local, &slice)]),
                    place(result, output),
                    &expected,
                )?;
            }
        }
        let transfer = [
            live(result),
            live(boxed),
            live(unsized_local),
            dead(array),
            json!({"Assign":[place(boxed,&boxed_ty_array),{"Use":[moved(allocated,&boxed_ty_array),"No"]}]}),
            dead(allocated),
            json!({"Assign":[place(unsized_local,&slice),{"UnaryOp":[{"Cast":{"Unsize":[slice,{"Length":length},[]]}},moved(boxed,&boxed_ty_array)]}]}),
        ];
        if rest[1..8].iter().copied().ne(&transfer) {
            return Err(BAD.into());
        }
        let mut expected = vec![
            dead(unsized_local),
            dead(boxed),
            json!({"Assign":[place(0,output),{"Use":[moved(result,output),"Yes"]}]}),
            dead(holder),
        ];
        expected.extend(retired);
        expected.push(json!("Return"));
        if tail.iter().copied().ne(&expected) {
            return Err(BAD.into());
        }
        Ok(c::Operation::VectorLiteral {
            element: kind(element)?,
            values,
        })
    }
}

impl Intrinsics {
    pub(crate) fn constructor(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        records: &RecordContext<'_>,
    ) -> Result<Option<c::Function>> {
        let Some(vector_id) = self.vector else {
            return Ok(None);
        };
        let output = &d.signature["output"];
        if output["Untagged"]["Adt"]["id"] != vector_id {
            return Ok(None);
        }
        let element = &output["Untagged"]["Adt"]["generics"]["types"][0];
        let Ok(width) = kind(element) else {
            return Ok(None);
        };
        let b = &d.body["Structured"];
        let steps = kinds(&b["body"])?;
        let Some(list) = steps.iter().find_map(|step| {
            let helper = source
                .translated
                .fun_decls
                .get(call_id(step).ok()?)?
                .as_ref()?;
            match helper.item_meta.diagnostic_item.as_str() {
                Some("box_new") => Some(true),
                Some("vec_from_elem") => Some(false),
                _ => None,
            }
        }) else {
            return Ok(None);
        };
        let parameters = d.signature["inputs"].as_array().ok_or(BAD)?;
        let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
        if !nominals::closed_local(d)
            || d.src != "Normal"
            || !d.item_meta.attr_info.public
            || json!(d.generics) != nominals::binders(false)
            || *output != vector(vector_id, element.clone())
            || d.signature != nominals::signature(&parameters.iter().collect::<Vec<_>>(), output)
            || b["bound_body_regions"] != if list { 2 } else { 0 }
            || b["locals"]["arg_count"] != parameters.len()
            || steps.first().copied() != Some(&live(0))
            || slots.len() <= parameters.len()
            || slots[0]["ty"] != *output
            || slots.iter().enumerate().any(|(i, v)| {
                v["index"] != i
                    || v["mutable"] != (i == 0 || i > parameters.len())
                    || v["borrowck_constraints"] != json!([])
                    || v.get("drop_flag_for") != Some(&Value::Null)
                    || (i > 0 && i <= parameters.len() && v["ty"] != parameters[i - 1])
            })
        {
            return Err(BAD.into());
        }
        let types = parameters
            .iter()
            .map(|t| kind(t).map(c::Type::UInt))
            .collect::<Result<Vec<_>>>()?;
        let mut captures = Captures {
            source,
            records,
            parameters,
            slots,
            values: vec![None; slots.len()],
            active: vec![false; slots.len()],
            instructions: vec![],
        };
        let operation = if list {
            captures.list(&steps, self, vector_id, element, output)?
        } else {
            captures.repeat(&steps, vector_id, element, output)?
        };
        let result = captures.push(operation);
        let block = c::Block {
            parameters: types
                .iter()
                .copied()
                .enumerate()
                .map(|(i, t)| (c::ValueId(i), t))
                .collect(),
            instructions: captures.instructions,
            terminator: c::Terminator::Return(result),
        };
        Ok(Some(c::Function {
            parameters: types,
            result: c::Type::Vector(c::VectorElement::UInt(width)),
            blocks: vec![block],
        }))
    }
}
