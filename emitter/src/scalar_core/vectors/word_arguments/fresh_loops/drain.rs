//! A straight line of captured pushes followed by a destructive while-let
//! fold. No user statement can observe the length or escape a reference.
use super::*;

impl Loop<'_> {
    pub(super) fn drain(
        &mut self,
        d: &l::Declaration,
        steps: &[&Value],
        v: &Value,
        opt: &Value,
    ) -> Result<c::Function> {
        let args = self.owner - 1;
        // Each parameter contributes one push, in arbitrary order, and
        // may be copied more than once. Bound expansion before creating SSA.
        if !(1..=64).contains(&args) || steps.len() != 24 + 10 * args {
            return Err(BAD.into());
        }
        let first = self.owner + 1;
        let acc = first + 3 * args;
        // Charon creates three regions per push after the initial drop
        // witness. The receiver and final pop add one more region each.
        let first_push = 6 + args;
        let first_pop = 8 + 4 * args;
        self.drop_region = first_push + 1;
        self.retired.splice(0..0, [dead(acc + 8), dead(acc + 6)]);
        self.types = vec![word(); args + 1];
        self.types.push(v.clone());
        let mut mutable_locals = vec![true];
        mutable_locals.extend(vec![false; args]);
        mutable_locals.push(true);
        for j in 0..args {
            self.types
                .extend([self.unit.clone(), mutable(v, j + 1), word()]);
            mutable_locals.extend([false, true, true]);
        }
        self.types.extend([
            word(),
            opt.clone(),
            mutable(v, args + 1),
            word(),
            word(),
            word(),
            word(),
            word(),
            word(),
            opt.clone(),
            mutable(v, args + 2),
        ]);
        mutable_locals.extend([
            true, true, true, false, true, true, true, true, true, true, true,
        ]);
        check_layout(
            d,
            &self.types,
            &mutable_locals,
            (first_pop + 5) as u32,
            nominals::signature(&vec![&word(); args], &word()),
            false,
        )?;
        let l = |i| self.local(i);
        self.construct(steps[4])?;
        exact(
            &steps[..6],
            &[
                live(0),
                live(acc + 6),
                live(acc + 8),
                live(self.owner),
                steps[4].clone(),
                json!({"Borrowck":{"FakeRead":l(self.owner)}}),
            ],
        )?;
        let mut order = vec![];
        for j in 0..args {
            let start = 6 + j * 9;
            let push = &steps[start..start + 9];
            let source = id(&push[4]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Local"])?;
            if !(1..=args).contains(&source) {
                return Err(BAD.into());
            }
            let region = first_push + 3 * j + usize::from(j != 0);
            self.push(push, first + j * 3, source, region)?;
            order.push(source - 1);
        }
        let end = &steps[6 + args * 9..];
        let init = number(&end[1]["Assign"][1]["Use"][0])?;
        let body = kinds(&end[3]["Loop"])?;
        if body.len() != 23 || *end[3] != json!({"Loop":end[3]["Loop"]}) {
            return Err(BAD.into());
        }
        let at = |i| l(acc + i);
        self.pop(&body[..5], acc + 1, first_pop)?;
        self.switch(body[5], acc + 1, [vec![], vec![json!({"Break":0})]], true)?;
        let n = number(&body[11]["Assign"][1]["BinaryOp"][2])?;
        let copy = |i| json!({"Copy":[at(i),self.copy]});
        let op = binary(body[11], at(6), copy(5), constant(n))?;
        let combine = binary(body[16], at(8), copy(4), copy(7))?;
        exact(
            &body[6..],
            &[
                live(acc + 3),
                self.payload(acc + 3, acc + 1),
                live(acc + 4),
                live(acc + 5),
                copied(at(5), at(0), &self.copy),
                body[11].clone(),
                assigned(at(4), moved(at(6))),
                dead(acc + 5),
                live(acc + 7),
                copied(at(7), at(3), &self.copy),
                body[16].clone(),
                assigned(at(0), moved(at(8))),
                dead(acc + 7),
                dead(acc + 4),
                dead(acc + 3),
                dead(acc + 1),
                json!({"Continue":0}),
            ],
        )?;
        exact(
            &end[..5],
            &[
                live(acc),
                assigned(at(0), constant(init)),
                json!({"Borrowck":{"FakeRead":at(0)}}),
                end[3].clone(),
                dead(acc + 1),
            ],
        )?;
        self.pop(&end[5..10], acc + 9, first_pop + 3)?;
        let some =
            &end[10]["Switch"]["branches"][1]["statements"][0]["kind"]["Assign"][1]["Use"][0];
        let fallback = number(some)?;
        self.switch(
            end[10],
            acc + 9,
            [
                vec![copied(l(0), at(0), &self.copy)],
                vec![assigned(l(0), constant(fallback))],
            ],
            false,
        )?;
        self.release(end[13], first_pop + 4, false)?;
        let mut tail = vec![dead(acc + 9), dead(acc), end[13].clone(), dead(self.owner)];
        tail.extend(self.retired.clone());
        tail.push(json!("Return"));
        exact(&end[11..], &tail)?;
        Ok(lower::drain(&order, init, op, n, combine))
    }
}
