//! Check the allocator, range, and each loop body independently. An element
//! is either computed before push or updated in its freshly appended slot.
use super::lower::{Append, Operand};
use super::*;
use crate::scalar_core::{ranges, vectors::bounded_map::set_all::check_index_mut_declaration};

impl Loop<'_> {
    fn helper(&self, step: &Value) -> Result<(Arithmetic, u32)> {
        let helper = nominals::function(self.source, target(step)?)?;
        if !nominals::closed_local(helper)
            || helper.item_meta.attr_info.public
            || helper.src != "Normal"
            || helper.body["Structured"]["locals"]["arg_count"] != 1
            || step["Call"]["call"]["func"]["Regular"]["generics"]
                != json!({"regions":[{"Body":27}],"types":[],"const_generics":[],"trait_refs":[]})
        {
            return Err(CALL.into());
        }
        let arg = loan(&word(), json!({"Var":{"Free":0}}), "Mut");
        let ty = mutable(&word(), 1);
        check_layout(
            helper,
            &[self.unit.clone(), ty.clone(), word()],
            &[true, false, true],
            2,
            nominals::signature(&[&arg], &self.unit),
            true,
        )?;
        let body = kinds(&helper.body["Structured"]["body"])?;
        let compute = *body.get(2).ok_or(BAD)?;
        let n = number(&compute["Assign"][1]["BinaryOp"][2])?;
        let out = deref(slot(1, &ty));
        let tmp = slot(2, &word());
        let op = binary(
            compute,
            tmp.clone(),
            json!({"Copy":[out,self.copy]}),
            constant(n),
        )?;
        exact(
            &body,
            &[
                live(0),
                live(2),
                compute.clone(),
                assigned(out, moved(tmp)),
                json!({"Assign":[slot(0,&self.unit),{"Aggregate":[{"Adt":[self.unit["Untagged"]["Adt"],null,null]},[]]}]}),
                dead(2),
                dead(1),
                json!("Return"),
            ],
        )?;
        Ok((op, n))
    }

    fn index_mut(&self, step: &Value) -> Result<()> {
        let mut bases = self.intrinsics.indices.keys();
        let base = *bases.next().ok_or(CALL)?;
        if bases.next().is_some() {
            return Err(CALL.into());
        }
        let mutation = nominals::function(self.source, target(step)?)?;
        check_index_mut_declaration(
            self.source,
            nominals::function(self.source, base)?,
            mutation,
        )?;
        let mut expected = self.intrinsics.word_index(base, &word(), 23)?;
        expected["Regular"]["kind"]["Fun"] = json!(mutation.def_id);
        if step["Call"]["call"]["func"] != expected {
            return Err(CALL.into());
        }
        self.call(step, 17, &[18, 19], Some(23))?;
        Ok(())
    }

    fn push_input(step: &Value) -> Result<(usize, Operand)> {
        match id(&step["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Local"])? {
            1 => Ok((1, Operand::Count)),
            10 => Ok((10, Operand::Index)),
            _ => Err(BAD.into()),
        }
    }

    fn computed_push(&self, steps: &[&Value], result: usize) -> Result<c::Function> {
        let l = |i| self.local(i);
        let mut expected = vec![
            live(11),
            live(12),
            borrowed(l(12), l(2), "TwoPhaseMut", &self.unit),
            live(13),
        ];
        // Charon materializes nonliteral operands from left to right.
        // Validate the original copies and their independent witnesses.
        let mut inputs = Vec::new();
        for slot in 14..result {
            let (source, value) = Self::push_input(steps.get(expected.len() + 1).ok_or(BAD)?)?;
            expected.extend([live(slot), copied(l(slot), l(source), &self.copy)]);
            inputs.push((slot, value));
        }
        let compute = *steps.get(expected.len()).ok_or(BAD)?;
        let terms = &compute["Assign"][1]["BinaryOp"];
        let mut inputs = inputs.into_iter();
        let mut operand = |term: &Value| -> Result<(Operand, Value)> {
            if term.get("Const").is_some() {
                let n = number(term)?;
                Ok((Operand::Literal(n), constant(n)))
            } else {
                let (slot, value) = inputs.next().ok_or(BAD)?;
                Ok((value, json!({"Copy":[l(slot),self.copy]})))
            }
        };
        let (left, lhs) = operand(&terms[1])?;
        let (right, rhs) = operand(&terms[2])?;
        if inputs.next().is_some() {
            return Err(BAD.into());
        }
        let op = binary(compute, l(result), lhs, rhs)?;
        expected.extend([compute.clone(), assigned(l(13), moved(l(result)))]);
        expected.extend((14..result).rev().map(dead));
        let push = *steps.get(expected.len()).ok_or(BAD)?;
        let call = self.call(push, 11, &[12, 13], Some(14))?;
        if !self.intrinsics.validate_returned_push(&call)? {
            return Err(CALL.into());
        }
        expected.extend([
            push.clone(),
            dead(13),
            dead(12),
            dead(11),
            dead(10),
            dead(9),
            dead(7),
            json!({"Continue":0}),
        ]);
        exact(steps, &expected)?;
        Ok(lower::populate(Append::Checked(op, left, right)))
    }

    pub(super) fn populate(
        &mut self,
        d: &l::Declaration,
        steps: &[&Value],
        v: &Value,
        opt: &Value,
    ) -> Result<c::Function> {
        if self.owner != 2 || !matches!(steps.len(), 24 | 26) {
            return Err(BAD.into());
        }
        let ty = &d.body["Structured"]["locals"]["locals"][3]["ty"];
        if ty["Untagged"]["Adt"]["generics"]["types"][0] != word() {
            return Err(BAD.into());
        }
        self.types = vec![
            v.clone(),
            word(),
            v.clone(),
            ty.clone(),
            ty.clone(),
            word(),
            ty.clone(),
            opt.clone(),
            mutable(ty, 1),
            mutable(ty, 2),
            word(),
            self.unit.clone(),
            mutable(v, 4),
            word(),
        ];
        // In the computed form Charon gives the arithmetic temporary
        // function-wide storage. Account for its lifetime on every edge,
        // then share the remaining outer schedule with the indexed form.
        let mut outer = steps.to_vec();
        let slots = d.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(BAD)?
            .len();
        let (regions, next, release, body_len) = if steps.len() == 26 {
            if !matches!(slots, 16 | 17) {
                return Err(BAD.into());
            }
            let result = slots - 1;
            if *outer.remove(23) != dead(result) || *outer.remove(1) != live(result) {
                return Err(BAD.into());
            }
            self.retired.insert(0, dead(result));
            self.types.resize(slots, word());
            self.drop_region = 5;
            (15, 9, 10, if slots == 16 { 27 } else { 30 })
        } else if slots == 14 {
            self.drop_region = 5;
            (15, 9, 14, 23)
        } else {
            self.types.extend([
                self.unit.clone(),
                mutable(&word(), 6),
                mutable(&word(), 7),
                mutable(&word(), 8),
                mutable(v, 9),
                size(),
                word(),
            ]);
            self.drop_region = 10;
            (28, 14, 19, 44)
        };
        let steps = outer.as_slice();
        let mut mutable_locals = vec![true; self.types.len()];
        for i in [1, 10, 11] {
            mutable_locals[i] = false;
        }
        if slots == 21 {
            mutable_locals[14] = false;
        }
        check_layout(
            d,
            &self.types,
            &mutable_locals,
            regions,
            nominals::signature(&[&word()], v),
            false,
        )?;
        let body = kinds(&steps[14]["Loop"])?;
        if body.len() != body_len || *steps[14] != json!({"Loop":steps[14]["Loop"]}) {
            return Err(BAD.into());
        }
        let l = |i| self.local(i);
        self.construct(steps[2])?;
        self.call(steps[10], 3, &[4], None)?;
        self.call(body[5], 7, &[8], Some(next))?;
        ranges::check_plain_range(
            self.source,
            ty,
            &steps[10]["Call"]["call"]["func"]["Regular"],
            &body[5]["Call"]["call"]["func"]["Regular"],
            &json!({"Body":next}),
        )
        .ok_or(BAD)?;
        self.release(steps[20], release, false)?;
        exact(
            steps,
            &[
                live(0),
                live(2),
                steps[2].clone(),
                json!({"Borrowck":{"FakeRead":l(2)}}),
                live(3),
                live(4),
                live(5),
                copied(l(5), l(1), &self.copy),
                json!({"Assign":[l(4),{"Aggregate":[{"Adt":[ty["Untagged"]["Adt"],null,null]},[constant(0),moved(l(5))]]}]}),
                dead(5),
                steps[10].clone(),
                dead(4),
                live(6),
                assigned(l(6), moved(l(3))),
                steps[14].clone(),
                dead(9),
                dead(7),
                dead(6),
                dead(3),
                assigned(l(0), moved(l(2))),
                steps[20].clone(),
                dead(2),
                dead(1),
                json!("Return"),
            ],
        )?;
        self.switch(body[7], 7, [vec![json!({"Break":0})], vec![]], false)?;
        exact(
            &body[..10],
            &[
                live(7),
                live(8),
                live(9),
                borrowed(l(9), l(6), "Mut", &self.unit),
                borrowed(l(8), deref(l(9)), "TwoPhaseMut", &self.unit),
                body[5].clone(),
                dead(8),
                body[7].clone(),
                live(10),
                self.payload(10, 7),
            ],
        )?;
        if slots == 14 {
            let (source, arg) = Self::push_input(body[14])?;
            self.push(&body[10..19], 11, source, 13)?;
            exact(
                &body[19..],
                &[dead(10), dead(9), dead(7), json!({"Continue":0})],
            )?;
            return Ok(lower::populate(Append::Copy(arg)));
        }
        if slots == 16 || slots == 17 {
            return self.computed_push(&body[10..], slots - 1);
        }
        self.push(&body[10..19], 11, 10, 18)?;
        self.index_mut(body[30])?;
        self.call(body[35], 14, &[15], Some(27))?;
        let (op, n) = self.helper(body[35])?;
        exact(
            &body[19..],
            &[
                live(14),
                live(15),
                live(16),
                live(17),
                live(18),
                borrowed(l(18), l(2), "Mut", &self.unit),
                live(19),
                live(20),
                copied(l(20), l(10), &self.copy),
                json!({"Assign":[l(19),{"UnaryOp":[{"Cast":size()["Untagged"]},moved(l(20))]}]}),
                dead(20),
                body[30].clone(),
                dead(19),
                dead(18),
                borrowed(l(16), deref(l(17)), "Mut", &self.unit),
                borrowed(l(15), deref(l(16)), "TwoPhaseMut", &self.unit),
                body[35].clone(),
                dead(15),
                dead(17),
                dead(16),
                dead(14),
                dead(10),
                dead(9),
                dead(7),
                json!({"Continue":0}),
            ],
        )?;
        Ok(lower::populate(Append::Checked(
            op,
            Operand::Index,
            Operand::Literal(n),
        )))
    }
}
