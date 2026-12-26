//! Source authority for one live scalar vector receiver. Reuse the ordinary
//! Index, push, Copy and drop witnesses before assigning a Core role.
mod byte_index;
mod field;
pub(crate) mod fresh_loops;
mod mutation;
mod nested;
mod observations;
mod optional;
mod paired;
mod pop;
mod rows;
mod series;
use super::{Intrinsics, Result, external_remove::canonical_unit, l, vector};
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf};
use core_ir::word_vectors::{Action, Element, Offset};
use serde_json::{Value, json};

const ROOT: &str = "expected a closed word vector receiver";
const FLOW: &str = "word vector move, borrow or result mismatch";
const CLEANUP: &str = "word vector release or unwind mismatch";
const CALL: &str = "word vector call or instantiation mismatch";

fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn scalar(kind: Element) -> Value {
    match kind {
        Element::U8 => json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}}),
        Element::U32 => word(),
        Element::Bool => json!({"Untagged":{"Scalar":"Bool"}}),
        Element::I32 => json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}),
        Element::F64 => json!({"Untagged":{"Scalar":{"Float":"F64"}}}),
    }
}
fn witness(source: &l::Source, element: Element) -> Result<Value> {
    match element {
        Element::Bool => readonly_host_leaf::copy_bool(source),
        Element::U8 => readonly_host_leaf::copy_u8(source),
        Element::U32 => readonly_host_leaf::copy_u32(source),
        Element::I32 => readonly_host_leaf::copy_i32(source),
        Element::F64 => readonly_host_leaf::copy_f64(source),
    }
}
// Live scalar receivers and closed fresh returns check these two extra
// scalar identities. Projected stores retain their own admission.
pub(super) fn same_element(a: &l::Type, b: &l::Type) -> bool {
    use l::{
        IntegerType::Signed,
        Scalar::{Float, Integer},
        Type::Scalar,
    };
    match (a, b) {
        (Scalar(Integer(Signed(x))), Scalar(Integer(Signed(y)))) => x == "I32" && x == y,
        (Scalar(Float(x)), Scalar(Float(y))) => x == "F64" && x == y,
        _ => super::push_intrinsic::same_type(a, b),
    }
}
fn size() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}})
}
fn loan(ty: &Value, region: Value, mode: &str) -> Value {
    json!({"Untagged":{"Ref":[region,ty,mode]}})
}
fn kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or(FLOW)?
        .iter()
        .map(|s| s.get("kind").ok_or_else(|| FLOW.into()))
        .collect()
}
fn live(i: usize) -> Value {
    json!({"StorageLive":i})
}
fn dead(i: usize) -> Value {
    json!({"StorageDead":i})
}
fn slot(i: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":i},"ty":ty})
}
fn borrowed(dest: Value, place: Value, kind: &str, unit: &Value) -> Value {
    json!({"Assign":[dest,{"Ref":{"place":place,"kind":kind,"ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}}}]})
}
fn copied(dest: Value, place: Value, witness: &Value) -> Value {
    json!({"Assign":[dest,{"Use":[{"Copy":[place,witness]},"Yes"]}]})
}

// Reconstruct the whole operation below, including the canonical
// decimal spelling and checked mode. Never trust the parsed offset alone.
fn checked_offset(step: &Value, witness: &Value) -> Result<Offset> {
    let binary = &step["Assign"][1]["BinaryOp"];
    let amount = binary[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<u32>().ok())
        .ok_or(FLOW)?;
    let (op, offset) = if binary[0] == json!({"Add":"Panic"}) {
        (json!({"Add":"Panic"}), Offset::Add(amount))
    } else {
        (json!({"Sub":"Panic"}), Offset::Sub(amount))
    };
    let value = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",amount.to_string()]}},"ty":word()}}});
    let lhs = json!({"Copy":[slot(7,&word()),witness]});
    if *step != json!({"Assign":[slot(8,&word()),{"BinaryOp":[op,lhs,value]}]}) {
        return Err(FLOW.into());
    }
    Ok(offset)
}

fn literal_index(call: &Value) -> Result<(Value, u32)> {
    let literal = &call["call"]["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1];
    let n = literal
        .as_str()
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|n| *n < u32::MAX)
        .ok_or(CALL)?;
    Ok((
        json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["Usize",n.to_string()]}},"ty":size()}}}),
        n,
    ))
}

fn check_layout(
    d: &l::Declaration,
    types: &[Value],
    mutable: &[bool],
    regions: u32,
    sig: Value,
    by_ref: bool,
) -> Result<()> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(ROOT)?;
    if types.len() != mutable.len() {
        return Err(ROOT.into());
    }
    if d.signature != sig
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(by_ref))
        || b["bound_body_regions"] != regions
        || slots.len() != types.len()
        || slots.iter().enumerate().any(|(i, slot)| {
            slot["index"] != i
                || slot["ty"] != types[i]
                || slot["mutable"] != mutable[i]
                || slot["borrowck_constraints"] != json!([])
                || slot.get("drop_flag_for") != Some(&Value::Null)
        })
    {
        return Err(ROOT.into());
    }
    Ok(())
}

enum IndexOperand {
    Literal,
    Paired {
        widened: Option<usize>,
        result: Option<usize>,
    },
    Parameter,
    Offset(Offset),
}

struct IndexSite<'a> {
    element: &'a Value,
    region: usize,
    cleanup: Option<usize>,
    operand: IndexOperand,
}

struct Frame<'a> {
    intrinsics: &'a Intrinsics,
    vector: Value,
    element: Value,
    args: usize,
}
impl Frame<'_> {
    fn check_exit(&self, block: &Value, unwind: bool) -> Result<()> {
        let mut expected = (1..=self.args).rev().map(dead).collect::<Vec<_>>();
        expected.push(if unwind {
            let panic=self.intrinsics.panic_in_cleanup.ok_or(CLEANUP)?;
            json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]})
        }else{json!("UnwindResume")});
        if kinds(block)?.into_iter().ne(expected.iter()) {
            return Err(CLEANUP.into());
        }
        Ok(())
    }
    fn release(&self, step: &Value, region: usize, unwind: bool) -> Result<()> {
        let drop = &step["Drop"];
        let ptr = &drop["fn_ptr"];
        let place = slot(1, &self.vector);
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
        self.check_exit(&drop["on_unwind"], unwind)
    }
    fn on_failure(&self, call: &Value, region: Option<usize>) -> Result<()> {
        let cleanup = &call["on_unwind"];
        if let Some(region) = region {
            let steps = kinds(cleanup)?;
            let (first, tail) = steps.split_first().ok_or(CLEANUP)?;
            self.release(first, region, true)?;
            let mut expected = (1..=self.args).rev().map(dead).collect::<Vec<_>>();
            expected.push(json!("UnwindResume"));
            if tail.iter().copied().ne(expected.iter()) {
                return Err(CLEANUP.into());
            }
            Ok(())
        } else {
            self.check_exit(cleanup, false)
        }
    }
    // Moves and removals produce no Copy operand. In particular, a
    // one-function module need not even have a Copy trait declaration.
    fn transfer(&self, d: &l::Declaration, s: &[&Value]) -> Result<Action> {
        let v = &self.vector;
        check_layout(
            d,
            &[v.clone(), v.clone()],
            &[true, false],
            1,
            nominals::signature(&[v], v),
            false,
        )?;
        let transfer = json!({"Assign":[slot(0,v),{"Use":[{"Move":slot(1,v)},"Yes"]}]});
        let drop = *s.get(2).ok_or(FLOW)?;
        if s != [&live(0), &transfer, drop, &dead(1), &json!("Return")] {
            return Err(FLOW.into());
        }
        self.release(drop, 0, false)?;
        Ok(Action::ReturnOwned)
    }

    fn remove(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        s: &[&Value],
        by_ref: bool,
    ) -> Result<Action> {
        let v = &self.vector;
        let (arg, local, loan_region, method_region, regions) = if by_ref {
            (
                loan(v, json!({"Var":{"Free":0}}), "Mut"),
                loan(v, json!({"Body":1}), "Mut"),
                2,
                6,
                7,
            )
        } else {
            (v.clone(), v.clone(), 1, 5, 8)
        };
        let receiver = loan(v, json!({"Body":loan_region}), "Mut");
        check_layout(
            d,
            &[self.element.clone(), local.clone(), receiver.clone()],
            &[true, !by_ref, true],
            regions,
            nominals::signature(&[&arg], &self.element),
            by_ref,
        )?;
        let unit =
            &s.get(2).ok_or(FLOW)?["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let place = if by_ref {
            json!({"kind":{"Projection":[slot(1,&local),"Deref"]},"ty":v})
        } else {
            slot(1, v)
        };
        let receiver = slot(2, &receiver);
        let capture = borrowed(receiver.clone(), place, "TwoPhaseMut", unit);
        let invoke = *s.get(3).ok_or(FLOW)?;
        let mut expected = vec![live(0), live(2), capture, invoke.clone(), dead(2)];
        if !by_ref {
            let drop = *s.get(5).ok_or(FLOW)?;
            self.release(drop, 7, false)?;
            expected.push(drop.clone());
        }
        expected.extend([dead(1), json!("Return")]);
        if s.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }
        let n = self.check_remove(
            source,
            invoke,
            receiver,
            method_region,
            (!by_ref).then_some(6),
        )?;
        Ok(Action::Remove(n))
    }

    fn check_remove(
        &self,
        source: &l::Source,
        invoke: &Value,
        receiver: Value,
        method_region: usize,
        drop_region: Option<usize>,
    ) -> Result<u32> {
        use super::length::{StandardVecMethod, check_standard_vec_method, vector_allocator};
        let call = &invoke["Call"];
        let target = call["call"]["func"]["Regular"]["kind"]["Fun"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(CALL)?;
        let decl = source
            .translated
            .fun_decls
            .get(target)
            .and_then(Option::as_ref)
            .ok_or(CALL)?;
        check_standard_vec_method(
            self.intrinsics.vector.ok_or(CALL)?,
            decl,
            StandardVecMethod::Remove,
        )?;
        let alloc = vector_allocator(self.intrinsics.global_allocator.ok_or(CALL)?);
        let func = json!({"Regular":{"kind":{"Fun":target},"generics":{"regions":[{"Body":method_region}],
            "types":[self.element,alloc],"const_generics":[],"trait_refs":[]}}});
        let (index, n) = literal_index(call)?;
        if *invoke
            != json!({"Call":{"call":{"func":func,"args":[{"Move":receiver},index],"safety":"Inherit"},
            "dest":slot(0,&self.element),"on_unwind":call["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        self.on_failure(call, drop_region)?;
        Ok(n)
    }

    fn read(
        &self,
        s: &[&Value],
        by_ref: bool,
        unit: &Value,
        copy: &Value,
        source: &l::Source,
        adjusted: bool,
    ) -> Result<Action> {
        let dynamic = self.args == 2;
        let first = self.args + 1;
        let item = slot(
            first,
            &loan(
                &self.element,
                json!({"Body":if by_ref {3}else{1}}),
                "Shared",
            ),
        );
        let receiver = slot(
            first + 1,
            &loan(&self.vector, json!({"Body":if by_ref {4}else{3}}), "Shared"),
        );
        let place = if by_ref {
            let arg = slot(1, &loan(&self.vector, json!({"Body":1}), "Shared"));
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector})
        } else {
            slot(1, &self.vector)
        };
        let mut expected = vec![live(0)];
        let mut offset = None;
        if adjusted {
            expected.push(live(8));
        }
        expected.extend([
            live(first),
            live(first + 1),
            borrowed(receiver.clone(), place, "Shared", unit),
        ]);
        if dynamic {
            let index_copy = readonly_host_leaf::copy_u32(source)?;
            expected.extend([live(5), live(6)]);
            if adjusted {
                let op = *s.get(9).ok_or(FLOW)?;
                offset = Some(checked_offset(op, &index_copy)?);
                expected.extend([
                    live(7),
                    copied(slot(7, &word()), slot(2, &word()), &index_copy),
                    op.clone(),
                    json!({"Assign":[slot(6,&word()),{"Use":[{"Move":slot(8,&word())},"Yes"]}]}),
                    dead(7),
                ]);
            } else {
                expected.push(copied(slot(6, &word()), slot(2, &word()), &index_copy));
            }
            expected.extend([json!({"Assign":[slot(5,&size()),{"UnaryOp":[{"Cast":size()["Untagged"]},{"Move":slot(6,&word())}]}]}),dead(6)]);
        }
        let invoke = *s.get(expected.len()).ok_or(FLOW)?;
        expected.push(invoke.clone());
        let source = json!({"kind":{"Projection":[item,"Deref"]},"ty":self.element});
        expected.push(copied(slot(0, &self.element), source, copy));
        if dynamic {
            expected.push(dead(5));
        }
        expected.extend([dead(first + 1), dead(first)]);
        if adjusted {
            expected.push(dead(8));
        }
        if !by_ref {
            let drop = *s.get(expected.len()).ok_or(FLOW)?;
            self.release(drop, 9, false)?;
            expected.push(drop.clone());
        }
        expected.extend((1..=self.args).rev().map(dead));
        expected.push(json!("Return"));
        if s.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }

        let operand = match offset {
            Some(op) => IndexOperand::Offset(op),
            None if dynamic => IndexOperand::Parameter,
            None => IndexOperand::Literal,
        };
        self.index_call(invoke, by_ref, operand, receiver, item)
    }

    fn index_call(
        &self,
        invoke: &Value,
        by_ref: bool,
        operand: IndexOperand,
        receiver: Value,
        item: Value,
    ) -> Result<Action> {
        self.index_site(
            invoke,
            IndexSite {
                element: &self.element,
                region: if by_ref { 8 } else { 7 },
                cleanup: (!by_ref).then_some(8),
                operand,
            },
            receiver,
            item,
        )
    }

    fn index_invocation(
        &self,
        invoke: &Value,
        site: &IndexSite<'_>,
        receiver: Value,
        item: Value,
    ) -> Result<Action> {
        let call = &invoke["Call"];
        let f = &call["call"]["func"]["Regular"];
        let id = f["kind"]["Fun"]
            .as_u64()
            .and_then(|id| usize::try_from(id).ok())
            .ok_or(CALL)?;
        let func = self.intrinsics.word_index(id, site.element, site.region)?;
        let (index, action) = match site.operand {
            IndexOperand::Literal | IndexOperand::Paired { widened: None, .. } => {
                let (index, literal) = literal_index(call)?;
                (index, Action::Read(literal))
            }
            IndexOperand::Paired {
                widened: Some(id), ..
            } => (json!({"Move":slot(id,&size())}), Action::ReadArgument),
            IndexOperand::Parameter => (json!({"Move":slot(5,&size())}), Action::ReadArgument),
            IndexOperand::Offset(op) => (json!({"Move":slot(5,&size())}), Action::ReadOffset(op)),
        };
        if *invoke
            != json!({"Call":{"call":{"func":func,"args":[{"Move":receiver},index],"safety":"Inherit"},"dest":item,"on_unwind":call["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        Ok(action)
    }

    fn index_site(
        &self,
        invoke: &Value,
        site: IndexSite<'_>,
        receiver: Value,
        item: Value,
    ) -> Result<Action> {
        let action = self.index_invocation(invoke, &site, receiver, item)?;
        let call = &invoke["Call"];
        // The arithmetic temporary remains live across these Index calls.
        // It must retire before all arguments on the unwind edge.
        let live_result = match site.operand {
            IndexOperand::Offset(_) => Some((2, 8)),
            IndexOperand::Paired { result, .. } => result.map(|id| (self.args, id)),
            _ => None,
        };
        if let Some((arity, result)) = live_result {
            let mut expected = vec![dead(result)];
            expected.extend((1..=arity).rev().map(dead));
            expected.push(json!("UnwindResume"));
            if site.cleanup.is_some()
                || self.args != arity
                || kinds(&call["on_unwind"])?.into_iter().ne(expected.iter())
            {
                return Err(CLEANUP.into());
            }
        } else {
            self.on_failure(call, site.cleanup)?;
        }
        Ok(action)
    }
    fn push(&self, s: &[&Value], by_ref: bool, unit: &Value, copy: &Value) -> Result<Action> {
        let temp = if by_ref { 3 } else { 4 };
        let place = if by_ref {
            let arg = slot(1, &loan(&self.vector, json!({"Body":1}), "Mut"));
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector})
        } else {
            slot(1, &self.vector)
        };
        let receiver = slot(
            temp,
            &loan(&self.vector, json!({"Body":if by_ref{2}else{1}}), "Mut"),
        );
        let arg = slot(temp + 1, &self.element);
        let borrow = borrowed(receiver.clone(), place, "TwoPhaseMut", unit);
        let copy = copied(arg.clone(), slot(2, &self.element), copy);
        let invoke = *s.get(if by_ref { 5 } else { 6 }).ok_or(FLOW)?;
        if by_ref {
            if s != [
                &live(0),
                &live(3),
                &borrow,
                &live(4),
                &copy,
                invoke,
                &dead(4),
                &dead(3),
                &dead(2),
                &dead(1),
                &json!("Return"),
            ] {
                return Err(FLOW.into());
            }
        } else {
            let transfer = json!({"Assign":[slot(0,&self.vector),{"Use":[{"Move":slot(1,&self.vector)},"Yes"]}]});
            let drop = *s.get(11).ok_or(FLOW)?;
            if s != [
                &live(0),
                &live(3),
                &live(4),
                &borrow,
                &live(5),
                &copy,
                invoke,
                &dead(5),
                &dead(4),
                &dead(3),
                &transfer,
                drop,
                &dead(2),
                &dead(1),
                &json!("Return"),
            ] {
                return Err(FLOW.into());
            }
            self.release(drop, 7, false)?;
        }
        self.push_call(invoke, by_ref, unit, receiver, arg)
    }

    fn push_call(
        &self,
        invoke: &Value,
        by_ref: bool,
        unit: &Value,
        receiver: Value,
        arg: Value,
    ) -> Result<Action> {
        let method_region = if by_ref { 6 } else { 5 };
        let dest = slot(if by_ref { 0 } else { 3 }, unit);
        self.check_push(invoke, dest, method_region, receiver, arg)?;
        self.on_failure(&invoke["Call"], (!by_ref).then_some(6))?;
        Ok(if by_ref {
            Action::PushBorrowed
        } else {
            Action::PushOwned
        })
    }

    fn check_push(
        &self,
        invoke: &Value,
        dest: Value,
        method_region: usize,
        receiver: Value,
        arg: Value,
    ) -> Result<()> {
        let call = &invoke["Call"];
        let func = &call["call"]["func"];
        if *invoke
            != json!({"Call":{"call":{"func":func,"args":[{"Move":receiver},{"Move":arg}],"safety":"Inherit"},"dest":dest,"on_unwind":call["on_unwind"]}})
            || func["Regular"]["generics"]["regions"] != json!([{"Body":method_region}])
            || !self.intrinsics.validate_push_operands(
                &serde_json::from_value(call.clone()).map_err(|_| CALL)?,
                same_element,
            )?
        {
            return Err(CALL.into());
        }
        Ok(())
    }
}

impl Intrinsics {
    pub(crate) fn word_element(&self, d: &l::Declaration) -> Option<Element> {
        if let Some(kind) = observations::slice_element(d) {
            return Some(kind);
        }
        let first = &d.signature["inputs"][0]["Untagged"];
        let ty = first.get("Ref").map_or(first, |r| &r[1]["Untagged"]);
        if ty["Adt"]["id"] != self.vector? {
            return None;
        }
        [
            Element::U8,
            Element::U32,
            Element::Bool,
            Element::I32,
            Element::F64,
        ]
        .into_iter()
        .find(|&kind| ty["Adt"]["generics"]["types"][0] == scalar(kind))
    }

    pub(crate) fn word_action(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        kind: Element,
    ) -> Result<Action> {
        let slice = observations::slice_element(d).is_some();
        if slice
            || (kind == Element::U32
                && d.signature["inputs"][0]["Untagged"]["Ref"][2] == "Shared"
                && kinds(&d.body["Structured"]["body"])?
                    .iter()
                    .any(|s| s.get("Loop").is_some()))
        {
            return observations::action(self, source, d, kind, slice);
        }
        let element = scalar(kind);
        let vector = vector(self.vector.ok_or(ROOT)?, element.clone());
        let b = &d.body["Structured"];
        let args = b["locals"]["arg_count"].as_u64().ok_or(ROOT)? as usize;
        let slots = b["locals"]["locals"].as_array().ok_or(ROOT)?;
        let s = kinds(&b["body"])?;
        let by_ref = d.signature["inputs"][0]["Untagged"].get("Ref").is_some();
        let frame = Frame {
            intrinsics: self,
            vector: vector.clone(),
            element: element.clone(),
            args,
        };
        if kind == Element::U8 && by_ref && d.signature["output"] == word() {
            let mode = &d.signature["inputs"][0]["Untagged"]["Ref"][2];
            if args == 2 && mode == "Shared" {
                return byte_index::read(source, d, &frame, &s);
            }
            if args == 1 && mode == "Mut" {
                return pop::action(source, d, &frame, &s);
            }
        }
        if d.signature["inputs"][0]["Untagged"]["Ref"][2] == "Mut"
            && s.iter().any(|step| mutation::is_index_mut(source, step))
        {
            return mutation::action(source, d, &frame, kind);
        }
        if args == 1 && !by_ref && d.signature["output"] == vector {
            return frame.transfer(d, &s);
        }
        let read = d.signature["output"] == element;
        // Checked integer arithmetic has a separate live result slot.
        // A floating operation moves both captured operands into slot 0.
        let checked = kind != Element::F64;
        if read
            && kind != Element::Bool
            && by_ref
            && matches!(
                (args, slots.len().checked_sub(usize::from(checked))),
                (1, Some(8)) | (2, Some(11 | 13)) | (3, Some(14))
            )
        {
            return frame.paired(source, d, &s, kind, checked.then_some(slots.len() - 1));
        }
        if args == 1 && read && slots.len() == 3 {
            return frame.remove(source, d, &s, by_ref);
        }
        if by_ref && args >= 2 && (!read || d.signature["inputs"][0]["Untagged"]["Ref"][2] == "Mut")
        {
            let count = s.iter().filter(|v| v.get("Call").is_some()).count();
            if count >= 2 {
                return frame.series(source, d, &s, &witness(source, kind)?, count);
            }
        }
        let adjusted = read && by_ref && args == 2 && slots.len() == 9;
        let unit =
            match (args, by_ref) {
                (1 | 2, _) if read => s.get(if adjusted { 4 } else { 3 }).ok_or(ROOT)?["Assign"][1]
                    ["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"]
                    .clone(),
                (2, _) => slots.get(if by_ref { 0 } else { 3 }).ok_or(ROOT)?["ty"].clone(),
                _ => return Err(ROOT.into()),
            };
        let (types, mutable, regions, sig) = if read {
            let arg = if by_ref {
                loan(&vector, json!({"Var":{"Free":0}}), "Shared")
            } else {
                vector.clone()
            };
            let mut types = vec![
                element.clone(),
                if by_ref {
                    loan(&vector, json!({"Body":1}), "Shared")
                } else {
                    vector.clone()
                },
            ];
            let mut mutable = vec![true, false];
            let index = word();
            let mut inputs = vec![&arg];
            if args == 2 {
                types.push(index.clone());
                inputs.push(&index);
                mutable.push(false);
            }
            types.extend([
                loan(&element, json!({"Body":if by_ref {3}else{1}}), "Shared"),
                loan(&vector, json!({"Body":if by_ref {4}else{3}}), "Shared"),
            ]);
            if args == 2 {
                types.extend([size(), word()]);
                if adjusted {
                    types.extend([word(), word()]);
                }
            }
            mutable.resize(types.len(), true);
            (
                types,
                mutable,
                if by_ref { 9 } else { 10 },
                nominals::signature(&inputs, &element),
            )
        } else if by_ref {
            let arg = loan(&vector, json!({"Var":{"Free":0}}), "Mut");
            (
                vec![
                    unit.clone(),
                    loan(&vector, json!({"Body":1}), "Mut"),
                    element.clone(),
                    loan(&vector, json!({"Body":2}), "Mut"),
                    element.clone(),
                ],
                vec![true, false, false, true, true],
                7,
                nominals::signature(&[&arg, &element], &unit),
            )
        } else {
            (
                vec![
                    vector.clone(),
                    vector.clone(),
                    element.clone(),
                    unit.clone(),
                    loan(&vector, json!({"Body":1}), "Mut"),
                    element.clone(),
                ],
                vec![true, true, false, false, true, true],
                8,
                nominals::signature(&[&vector, &element], &vector),
            )
        };
        if !canonical_unit(source, &unit) {
            return Err(ROOT.into());
        }
        check_layout(d, &types, &mutable, regions, sig, by_ref)?;
        let copy = witness(source, kind)?;
        if read {
            frame.read(&s, by_ref, &unit, &copy, source, adjusted)
        } else {
            frame.push(&s, by_ref, &unit, &copy)
        }
    }
}
