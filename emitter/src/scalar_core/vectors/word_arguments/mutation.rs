//! Ordered scalar edits on one &mut Vec. Validate the Charon calls
//! and follow local moves and reborrows in source order. No reference enters
//! Core. A later borrow invalidates the old cursor, but not scalar copies.
use super::*;
use crate::scalar_core::vectors::bounded_map::set_all::check_index_mut_declaration;
use core_ir::{
    Arithmetic,
    word_vectors::{Edit, Step},
};

const BAD: &str = "unsupported mutable vector loan or scalar edit";
fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|x| x.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn target<'a>(source: &'a l::Source, call: &Value) -> Result<&'a l::Declaration> {
    let i = id(&call["call"]["func"]["Regular"]["kind"]["Fun"])?;
    source
        .translated
        .fun_decls
        .get(i)
        .and_then(Option::as_ref)
        .filter(|d| d.def_id == i)
        .ok_or_else(|| CALL.into())
}
pub(super) fn is_index_mut(source: &l::Source, step: &Value) -> bool {
    target(source, &step["Call"])
        .is_ok_and(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("index_mut"))
}

#[derive(Clone, Copy)]
enum Binding {
    Vector(bool),
    Item(usize, bool),
    Scalar(usize, Element),
    Offset(usize),
    Unit,
}

#[derive(Clone)]
struct Scope<'a> {
    types: &'a [Value],
    regions: usize,
    live: Vec<bool>,
    locals: Vec<Option<Binding>>,
}

impl Scope<'_> {
    fn local(&self, p: &Value) -> Result<usize> {
        let i = id(&p["kind"]["Local"])?;
        if self.live.get(i) != Some(&true) || p != &slot(i, &self.types[i]["ty"]) {
            return Err(BAD.into());
        }
        Ok(i)
    }
    fn get(&self, p: &Value) -> Result<Binding> {
        self.locals[self.local(p)?].ok_or_else(|| BAD.into())
    }
    fn take(&mut self, op: &Value) -> Result<Binding> {
        let p = op.get("Move").ok_or(BAD)?;
        if *op != json!({"Move":p}) {
            return Err(BAD.into());
        }
        let i = self.local(p)?;
        self.locals[i].take().ok_or_else(|| BAD.into())
    }
    fn release(&mut self, step: &Value) -> Result<()> {
        let i = id(&step["StorageDead"])?;
        if i == 0 || self.live.get(i) != Some(&true) || *step != dead(i) {
            return Err(CLEANUP.into());
        }
        self.live[i] = false;
        self.locals[i] = None;
        Ok(())
    }
    fn region(&self, r: &Value) -> Result<usize> {
        let n = id(&r["Body"])?;
        if n == 0 || n >= self.regions || r != &json!({"Body":n}) {
            return Err(BAD.into());
        }
        Ok(n)
    }
    fn deref(&self, p: &Value) -> Result<Binding> {
        let base = &p["kind"]["Projection"][0];
        if p != &json!({"kind":{"Projection":[base,"Deref"]},"ty":base["ty"]["Untagged"]["Ref"][1]})
        {
            return Err(BAD.into());
        }
        self.get(base)
    }
}

struct Reader<'a, 'b> {
    source: &'a l::Source,
    frame: &'a Frame<'b>,
    element: Element,
    parameters: Vec<Element>,
    steps: Vec<Step>,
    cursor: usize,
}

fn argument(ty: &Value, element: Element) -> Result<Element> {
    if ty == &word() {
        Ok(Element::U32)
    } else if ty == &scalar(Element::Bool) {
        Ok(Element::Bool)
    } else if ty == &scalar(element) {
        Ok(element)
    } else {
        Err(BAD.into())
    }
}

pub(super) fn action(
    source: &l::Source,
    d: &l::Declaration,
    frame: &Frame<'_>,
    element: Element,
) -> Result<Action> {
    let inputs = d.signature["inputs"].as_array().ok_or(BAD)?;
    let parameters = inputs
        .iter()
        .skip(1)
        .map(|ty| argument(ty, element))
        .collect::<Result<Vec<_>>>()?;
    let mut args = vec![Binding::Vector(true)];
    args.extend(
        parameters
            .iter()
            .enumerate()
            .map(|(i, &ty)| Binding::Scalar(i, ty)),
    );
    let mut reader = Reader {
        source,
        frame,
        element,
        parameters,
        steps: vec![],
        cursor: 0,
    };
    let result = match reader.body(d, args, false)? {
        Binding::Unit => None,
        Binding::Scalar(slot, ty) if ty == element => Some(slot),
        _ => return Err(BAD.into()),
    };
    let edit = Edit::new(reader.parameters, reader.steps, result).ok_or(BAD)?;
    Ok(Action::Edit(edit))
}

impl Reader<'_, '_> {
    fn emit(&mut self, step: Step) -> usize {
        let slot = self.parameters.len() + self.steps.len();
        self.steps.push(step);
        slot
    }
    fn check_type(&self, scope: &Scope<'_>, value: Binding, ty: &Value) -> Result<()> {
        let ok = match value {
            Binding::Scalar(_, t) => *ty == scalar(t),
            Binding::Offset(_) => *ty == size(),
            Binding::Unit => canonical_unit(self.source, ty),
            Binding::Vector(writable) | Binding::Item(_, writable) => {
                let base = if matches!(value, Binding::Vector(_)) {
                    &self.frame.vector
                } else {
                    &self.frame.element
                };
                let region = &ty["Untagged"]["Ref"][0];
                scope.region(region)?;
                *ty == loan(
                    base,
                    region.clone(),
                    if writable { "Mut" } else { "Shared" },
                )
            }
        };
        if ok { Ok(()) } else { Err(BAD.into()) }
    }
    fn store(&mut self, scope: &mut Scope<'_>, dst: &Value, value: Binding) -> Result<()> {
        self.check_type(scope, value, &dst["ty"])?;
        if dst["kind"].get("Local").is_some() {
            let i = scope.local(dst)?;
            if scope.locals[i].is_some() && scope.types[i]["mutable"] != true {
                return Err(BAD.into());
            }
            scope.locals[i] = Some(value);
        } else {
            let (Binding::Item(n, true), Binding::Scalar(v, ty)) = (scope.deref(dst)?, value)
            else {
                return Err(BAD.into());
            };
            if n != self.cursor || ty != self.element {
                return Err(BAD.into());
            }
            self.emit(Step::Store(v));
        }
        Ok(())
    }
    fn constant(&mut self, op: &Value) -> Result<Binding> {
        let raw = &op["Const"]["Untagged"];
        let ty = &raw["ty"];
        let offset = *ty == size();
        let (kind, lit, element) = if *ty == scalar(Element::Bool) {
            let flag = raw["kind"]["Bool"].as_bool().ok_or(BAD)?;
            (
                json!({"Bool":flag}),
                core_ir::Value::Bool(flag),
                Element::Bool,
            )
        } else {
            let n = &raw["kind"]["Integer"]["Unsigned"][1];
            let v = n.as_str().and_then(|s| s.parse::<u32>().ok()).ok_or(BAD)?;
            let (name, width, element) = if offset {
                ("Usize", core_ir::UInt::U32, Element::U32)
            } else if *ty == word() {
                ("U32", core_ir::UInt::U32, Element::U32)
            } else if *ty == scalar(Element::U8) && v <= u8::MAX.into() {
                ("U8", core_ir::UInt::U8, Element::U8)
            } else {
                return Err(BAD.into());
            };
            (
                json!({"Integer":{"Unsigned":[name,v.to_string()]}}),
                core_ir::Value::UInt {
                    ty: width,
                    value: v.into(),
                },
                element,
            )
        };
        if *op != json!({"Const":{"Untagged":{"kind":kind,"ty":ty}}}) {
            return Err(BAD.into());
        }
        let index = self.emit(Step::Literal(lit));
        Ok(if offset {
            Binding::Offset(index)
        } else {
            Binding::Scalar(index, element)
        })
    }
    fn operand(&mut self, scope: &mut Scope<'_>, op: &Value) -> Result<Binding> {
        if op.get("Const").is_some() {
            return self.constant(op);
        }
        if op.get("Move").is_some() {
            return scope.take(op);
        }
        let place = &op["Copy"][0];
        let ty = argument(&place["ty"], self.element)?;
        if *op != json!({"Copy":[place,witness(self.source,ty)?]}) {
            return Err(BAD.into());
        }
        if place["kind"].get("Local").is_some() {
            return scope.get(place);
        }
        if !matches!(scope.deref(place)?,Binding::Item(n,_) if n==self.cursor) || ty != self.element
        {
            return Err(BAD.into());
        }
        Ok(Binding::Scalar(self.emit(Step::Read), ty))
    }
    fn assignment(&mut self, scope: &mut Scope<'_>, step: &Value) -> Result<()> {
        let dest = &step["Assign"][0];
        let rv = &step["Assign"][1];
        if *step != json!({"Assign":[dest,rv]}) {
            return Err(BAD.into());
        }
        let value = if let Some(r) = rv.get("Ref") {
            let kind = r["kind"].as_str().ok_or(BAD)?;
            let mode = match kind {
                "Mut" | "TwoPhaseMut" => true,
                "Shared" => false,
                _ => return Err(BAD.into()),
            };
            let place = &r["place"];
            let unit = &r["ptr_metadata"]["Const"]["Untagged"]["ty"];
            if !canonical_unit(self.source, unit)
                || *step != borrowed(dest.clone(), place.clone(), kind, unit)
            {
                return Err(BAD.into());
            }
            match scope.deref(place)? {
                Binding::Vector(m) if m || !mode => Binding::Vector(mode),
                Binding::Item(n, m) if n == self.cursor && (m || !mode) => Binding::Item(n, mode),
                _ => return Err(BAD.into()),
            }
        } else if let Some(op) = rv.get("Use") {
            if *rv != json!({"Use":[op[0],"Yes"]}) {
                return Err(BAD.into());
            }
            self.operand(scope, &op[0])?
        } else if let Some(op) = rv.get("UnaryOp") {
            if *rv != json!({"UnaryOp":[{"Cast":size()["Untagged"]},op[1]]}) {
                return Err(BAD.into());
            }
            let Binding::Scalar(v, Element::U32) = self.operand(scope, &op[1])? else {
                return Err(BAD.into());
            };
            Binding::Offset(v)
        } else if let Some(binary) = rv.get("BinaryOp") {
            let op = match &binary[0] {
                x if x == &json!({"Add":"Panic"}) => Arithmetic::Add,
                x if x == &json!({"Sub":"Panic"}) => Arithmetic::Sub,
                x if x == &json!({"Mul":"Panic"}) => Arithmetic::Mul,
                _ => return Err(BAD.into()),
            };
            if *rv != json!({"BinaryOp":[binary[0],binary[1],binary[2]]}) {
                return Err(BAD.into());
            }
            let Binding::Scalar(left, element) = self.operand(scope, &binary[1])? else {
                return Err(BAD.into());
            };
            let Binding::Scalar(right, right_ty) = self.operand(scope, &binary[2])? else {
                return Err(BAD.into());
            };
            if element != right_ty {
                return Err(BAD.into());
            }
            let ty = match element {
                Element::U8 => core_ir::UInt::U8,
                Element::U32 => core_ir::UInt::U32,
                _ => return Err(BAD.into()),
            };
            Binding::Scalar(
                self.emit(Step::Checked {
                    ty,
                    op,
                    left,
                    right,
                }),
                element,
            )
        } else if canonical_unit(self.source, &dest["ty"])
            && *rv == json!({"Aggregate":[{"Adt":[dest["ty"]["Untagged"]["Adt"],null,null]},[]]})
        {
            Binding::Unit
        } else {
            return Err(BAD.into());
        };
        self.store(scope, dest, value)
    }

    fn invoke(&mut self, scope: &mut Scope<'_>, step: &Value, cleanup: &[Value]) -> Result<()> {
        let call = &step["Call"];
        let d = target(self.source, call)?;
        let args = call["call"]["args"].as_array().ok_or(CALL)?;
        let dest = &call["dest"];
        let function = &call["call"]["func"];
        let region = scope.region(&function["Regular"]["generics"]["regions"][0])?;
        if *step
            != json!({"Call":{"call":{"func":function,"args":args,"safety":"Inherit"},"dest":dest,"on_unwind":call["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        if kinds(&call["on_unwind"])?.into_iter().ne(cleanup.iter()) {
            return Err(CLEANUP.into());
        }
        let value = if d.item_meta.is_local {
            // Inline one closed scalar helper. No vector or escaping reference
            // can cross the call, and the helper cannot make further calls.
            if d.item_meta.attr_info.public
                || !nominals::closed_local(d)
                || d.src != "Normal"
                || *function
                    != json!({"Regular":{"kind":{"Fun":d.def_id},"generics":{"regions":[{"Body":region}],"types":[],"const_generics":[],"trait_refs":[]}}})
            {
                return Err(CALL.into());
            }
            let values = args
                .iter()
                .map(|a| self.operand(scope, a))
                .collect::<Result<Vec<_>>>()?;
            if !matches!(values.first(),Some(Binding::Item(n,true)) if *n==self.cursor) {
                return Err(BAD.into());
            }
            self.body(d, values, true)?
        } else {
            let [receiver, index] = args.as_slice() else {
                return Err(CALL.into());
            };
            let Binding::Vector(writable) = scope.take(receiver)? else {
                return Err(CALL.into());
            };
            let Binding::Offset(index) = self.operand(scope, index)? else {
                return Err(CALL.into());
            };
            let vectors = self.frame.intrinsics;
            let mut bases = vectors.indices.keys();
            let base = *bases.next().ok_or(CALL)?;
            if bases.next().is_some() {
                return Err(CALL.into());
            }
            let mut expected = vectors.word_index(base, &self.frame.element, region)?;
            if writable {
                let declaration = nominals::function(self.source, base)?;
                check_index_mut_declaration(self.source, declaration, d).map_err(
                    |_| "mutable vector requires exact standard Vec IndexMut and inherited Index",
                )?;
                expected["Regular"]["kind"]["Fun"] = json!(d.def_id);
            }
            if *function != expected {
                return Err(CALL.into());
            }
            self.emit(Step::Borrow { index, writable });
            self.cursor += 1;
            Binding::Item(self.cursor, writable)
        };
        self.store(scope, dest, value)
    }

    /// A scalar early return may skip later effects but cannot skip the
    /// check on a loan already acquired. Only a literal is hoisted.
    fn return_if(&mut self, scope: &mut Scope<'_>, step: &Value) -> Result<()> {
        let switch = &step["Switch"];
        let branches = switch["branches"].as_array().ok_or(BAD)?;
        let [fallthrough, exit] = branches.as_slice() else {
            return Err(BAD.into());
        };
        let data = &switch["data"];
        let operand = &data["scrutinee"]["Value"];
        let when = data["branches"][0][0]["Untagged"]["kind"]["Bool"]
            .as_bool()
            .ok_or(BAD)?;
        let key = json!({"Untagged":{"kind":{"Bool":when},"ty":scalar(Element::Bool)}});
        if *step
            != json!({"Switch":{"data":{"scrutinee":{"Value":operand},"branches":[[key,1]],"fallback":0},"branches":branches}})
            || !kinds(fallthrough)?.is_empty()
        {
            return Err(BAD.into());
        }
        let Binding::Scalar(condition, Element::Bool) = self.operand(scope, operand)? else {
            return Err(BAD.into());
        };
        let arm = kinds(exit)?;
        let [assign, cleanup @ .., ret] = arm.as_slice() else {
            return Err(BAD.into());
        };
        if **ret != "Return"
            || assign["Assign"][0]["kind"]["Local"] != 0
            || assign["Assign"][1]["Use"][0].get("Const").is_none()
        {
            return Err(BAD.into());
        }
        let mut returned = scope.clone();
        self.assignment(&mut returned, assign)?;
        for release in cleanup {
            returned.release(release)?;
        }
        if returned.live[1..].iter().any(|v| *v) {
            return Err(CLEANUP.into());
        }
        let Some(Binding::Scalar(value, element)) = returned.locals[0] else {
            return Err(BAD.into());
        };
        if element != self.element {
            return Err(BAD.into());
        }
        self.emit(Step::ReturnIf {
            condition,
            when,
            value,
        });
        Ok(())
    }

    fn body(&mut self, d: &l::Declaration, args: Vec<Binding>, helper: bool) -> Result<Binding> {
        let b = &d.body["Structured"];
        let rows = b["locals"]["locals"].as_array().ok_or(BAD)?;
        let regions = id(&b["bound_body_regions"])?;
        let count = args.len();
        if count == 0
            || rows.len() <= count
            || b["locals"]["arg_count"] != count
            || rows[0]["mutable"] != true
            || rows.iter().enumerate().any(|(i, s)| {
                s["index"] != i
                    || s["borrowck_constraints"] != json!([])
                    || s.get("drop_flag_for") != Some(&Value::Null)
                    || !s["mutable"].is_boolean()
            })
        {
            return Err(BAD.into());
        }
        let base = if helper {
            &self.frame.element
        } else {
            &self.frame.vector
        };
        let mut inputs = vec![loan(base, json!({"Var":{"Free":0}}), "Mut")];
        let mut scope = Scope {
            types: rows,
            regions,
            live: vec![false; rows.len()],
            locals: vec![None; rows.len()],
        };
        for (i, value) in (1..).zip(args) {
            if i > 1 {
                let Binding::Scalar(_, ty) = value else {
                    return Err(BAD.into());
                };
                inputs.push(scalar(ty));
            }
            self.check_type(&scope, value, &rows[i]["ty"])?;
            scope.live[i] = true;
            scope.locals[i] = Some(value);
        }
        if rows[1]["ty"] != loan(base, json!({"Body":1}), "Mut")
            || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
            || d.signature
                != nominals::signature(&inputs.iter().collect::<Vec<_>>(), &rows[0]["ty"])
        {
            return Err(ROOT.into());
        }

        let steps = kinds(&b["body"])?;
        let Some((last, steps)) = steps.split_last() else {
            return Err(BAD.into());
        };
        if **last != "Return" {
            return Err(BAD.into());
        }
        // Charon keeps checked arithmetic temporaries alive for the whole
        // function, cleaning them up before the arguments on unwind.
        let mut cleanup = steps
            .iter()
            .filter(|s| s["Assign"][1].get("BinaryOp").is_some())
            .map(|s| id(&s["Assign"][0]["kind"]["Local"]))
            .collect::<Result<Vec<_>>>()?;
        cleanup.sort_unstable();
        let cleanup = cleanup
            .into_iter()
            .rev()
            .chain((1..=count).rev())
            .map(dead)
            .chain([json!("UnwindResume")])
            .collect::<Vec<_>>();
        for &step in steps {
            if let Some(i) = step.get("StorageLive") {
                let i = id(i)?;
                if scope.live.get(i) != Some(&false) || *step != live(i) {
                    return Err(BAD.into());
                }
                scope.live[i] = true;
            } else if step.get("StorageDead").is_some() {
                scope.release(step)?;
            } else if !helper && step.get("Switch").is_some() {
                self.return_if(&mut scope, step)?;
            } else if step.get("Assign").is_some() {
                self.assignment(&mut scope, step)?;
            } else if step.get("Call").is_some() && !helper {
                self.invoke(&mut scope, step, &cleanup)?;
            } else if let Some(place) = step["Borrowck"].get("FakeRead") {
                if *step != json!({"Borrowck":{"FakeRead":place}}) {
                    return Err(BAD.into());
                }
                scope.get(place)?;
            } else {
                return Err(BAD.into());
            }
        }
        if scope.live[1..].iter().any(|v| *v) {
            return Err(CLEANUP.into());
        }
        match scope.locals[0] {
            Some(v @ Binding::Scalar(_, ty)) if ty == self.element => Ok(v),
            Some(Binding::Unit) => Ok(Binding::Unit),
            _ => Err(BAD.into()),
        }
    }
}
