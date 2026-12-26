//! One standard next or next_back consumed in the root frame. Never
//! export the cursor, the receiver loan, or a borrowed str result.
use super::*;
mod compile;
use c::{Comparison, OptionPayload};
use compile::{Arm, build};
const REJECT: &str = "unsupported scalar char observation";

pub(super) fn candidate(s: &[&Value]) -> bool {
    s.windows(2)
        .any(|p| p[0].get("Call").is_some() && p[1]["Assign"][1]["Ref"]["kind"] == "TwoPhaseMut")
}

fn checked(ok: bool) -> Result<()> {
    if ok { Ok(()) } else { Err(REJECT.into()) }
}
fn literal(arg: &Value) -> Result<char> {
    let c = arg["Const"]["Untagged"]["kind"]["Char"]
        .as_str()
        .and_then(|s| s.chars().next())
        .ok_or(REJECT)?;
    checked(*arg == json!({"Const":{"Untagged":{"kind":{"Char":c},"ty":char_ty()}}}))?;
    Ok(c)
}

fn continue_with<'a>(branch: &'a Value, rest: &[&'a Value]) -> Result<Vec<&'a Value>> {
    let mut body = block(branch)?;
    if body.last().is_none_or(|k| **k != "Return") {
        body.extend_from_slice(rest)
    }
    Ok(body)
}

fn comparison(e: &Value, source: &Value) -> Result<(Comparison, char)> {
    let op = &e["BinaryOp"];
    let kind = match op[0].as_str() {
        Some("Eq") => Comparison::Equal,
        Some("Ne") => Comparison::NotEqual,
        Some("Lt") => Comparison::Less,
        Some("Le") => Comparison::LessEqual,
        Some("Gt") => Comparison::Greater,
        Some("Ge") => Comparison::GreaterEqual,
        _ => return Err(REJECT.into()),
    };
    checked(*e == json!({"BinaryOp":[op[0],{"Move":source},op[2]]}))?;
    Ok((kind, literal(&op[2])?))
}

impl Frame<'_> {
    fn peek_tail(&self, s: &[&Value], dead: &[usize]) -> Result<()> {
        checked(
            s.len() == dead.len() + 1
                && s.last().is_some_and(|x| **x == "Return")
                && s.iter()
                    .zip(dead)
                    .all(|(k, n)| **k == json!({"StorageDead":n})),
        )
    }
    fn peek_literal(&self, k: &Value, ty: Type) -> Result<Arm> {
        let arg = &k["Assign"][1]["Use"][0];
        checked(*k == json!({"Assign":[self.place(0),{"Use":[arg,"Yes"]}]}))?;
        let inner = &arg["Const"]["Untagged"]["kind"];
        match ty {
            Type::Bool => {
                let value = inner["Bool"].as_bool().ok_or(REJECT)?;
                checked(
                    *arg == json!({"Const":{"Untagged":{"kind":{"Bool":value},"ty":boolean()}}}),
                )?;
                Ok(Arm::Bool(value))
            }
            WORD => {
                let n = inner["Integer"]["Unsigned"][1]
                    .as_str()
                    .and_then(|v| v.parse::<u32>().ok())
                    .ok_or(REJECT)?;
                checked(
                    *arg == json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word("U32")}}}),
                )?;
                Ok(Arm::Number(n))
            }
            Type::String => Ok(Arm::Literal(literal(arg)?)),
            _ => Err(REJECT.into()),
        }
    }
    fn peek_cases(&self, s: &[&Value], ty: Type, payload: &Value) -> Result<Arm> {
        let switch = &s[0]["Switch"];
        let labels = switch["data"]["branches"].as_array().ok_or(REJECT)?;
        let targets = switch["branches"].as_array().ok_or(REJECT)?;
        let fallback = id(&switch["data"]["fallback"])?;
        checked(
            !labels.is_empty()
                && labels.len() <= 32
                && fallback < targets.len()
                && targets.len() <= labels.len() + 1
                && *s[0]
                    == json!({"Switch":{"data":{"scrutinee":{"Value":{"Copy":[payload,self.copy(&char_ty())?]}},
             "branches":labels,"fallback":fallback},"branches":targets}}),
        )?;
        let mut tests = Vec::new();
        let mut seen = BTreeSet::new();
        let mut used = BTreeSet::from([fallback]);
        for pair in labels {
            let c = literal(&json!({"Const":pair[0]}))?;
            let arm = id(&pair[1])?;
            checked(*pair == json!([pair[0], arm]) && arm < targets.len() && seen.insert(c))?;
            used.insert(arm);
            tests.push((c, arm))
        }
        checked(used.len() == targets.len())?;
        let arms = targets
            .iter()
            .map(|b| self.peek_arm(&continue_with(b, &s[1..])?, ty, Some(payload), false))
            .collect::<Result<_>>()?;
        Ok(Arm::Cases {
            tests,
            arms,
            default: fallback,
        })
    }
    fn peek_arm(
        &self,
        s: &[&Value],
        ty: Type,
        payload: Option<&Value>,
        cases: bool,
    ) -> Result<Arm> {
        let first = *s.first().ok_or(REJECT)?;
        if first.get("Assign").is_some() {
            self.peek_tail(&s[1..], &[4, 2, 1])?;
            return self.peek_literal(first, ty);
        }
        if s.len() == 5 && *first == json!({"StorageDead":4}) && *s[1] == json!({"StorageDead":2}) {
            self.peek_tail(&s[3..], &[1])?;
            return self.peek_literal(s[2], ty);
        }
        let payload = payload.ok_or(REJECT)?;
        if cases && first.get("Switch").is_some() {
            return self.peek_cases(s, ty, payload);
        }
        checked(
            s.len() >= 8
                && self.slots.len() >= 7
                && *first == json!({"StorageLive":6})
                && *s[1] == self.use_copy(6, payload.clone())?,
        )?;
        if ty == Type::String {
            checked(*s[2] == self.use_copy(0, self.place(6))?)?;
            self.peek_tail(&s[3..], &[6, 4, 2, 1])?;
            return Ok(Arm::Current);
        }
        checked(
            s.len() >= 11
                && self.slots.len() == 8
                && *s[2] == json!({"StorageLive":7})
                && *s[3] == self.use_copy(7, self.place(6))?,
        )?;
        self.peek_tail(&s[5..], &[7, 6, 4, 2, 1])?;
        self.peek_read(s[4], 7, ty)
    }
    fn peek_read(&self, k: &Value, value: usize, ty: Type) -> Result<Arm> {
        let e = &k["Assign"][1];
        checked(*k == json!({"Assign":[self.place(0),e]}) && *self.ty(value) == char_ty())?;
        if ty == WORD {
            checked(
                *e == json!({"UnaryOp":[{"Cast":word("U32")["Untagged"]},{"Move":self.place(value)}]}),
            )?;
            Ok(Arm::Current)
        } else {
            checked(ty == Type::Bool)?;
            let (op, constant) = comparison(e, &self.place(value))?;
            Ok(Arm::Test(op, constant))
        }
    }
    fn peek_range(&self, body: &Value, payload: Value, rest: &[&Value]) -> Result<(Arm, Arm)> {
        let mut code = block(body)?;
        let value = json!({"Copy":[payload,self.copy(&char_ty())?]});
        let mut bounds = ['\0'; 2];
        for (pos, n) in [6, 7].into_iter().enumerate() {
            let [set, test] = code.as_slice() else {
                return Err(REJECT.into());
            };
            let arg = &set["Assign"][1]["BinaryOp"][if pos == 0 { 1 } else { 2 }];
            bounds[pos] = literal(arg)?;
            let pair = if pos == 0 {
                json!(["Le", arg, value])
            } else {
                json!(["Le", value, arg])
            };
            checked(**set == json!({"Assign":[self.place(n),{"BinaryOp":pair}]}))?;
            let (yes, no) = self.branch(test, n)?;
            checked(no.is_empty())?;
            code = yes;
        }
        let outcome = |s: &[&Value], expected: bool| -> Result<()> {
            let (k, tail) = s.split_first().ok_or(REJECT)?;
            checked(
                matches!(self.peek_literal(k,Type::Bool)?,Arm::Bool(value) if value==expected),
            )?;
            self.peek_tail(tail, &[4, 2, 7, 6, 1])
        };
        outcome(&code, true)?;
        outcome(rest, false)?;
        Ok((Arm::Range(bounds[0], bounds[1]), Arm::Bool(false)))
    }
    fn peek_match(&self, s: &[&Value], ty: Type) -> Result<(Arm, Arm)> {
        let switch = &s[0]["Switch"];
        let branches = switch["branches"].as_array().ok_or(REJECT)?;
        checked(branches.len() == 2)?;
        let disc = |tag: usize, target: usize| json!([{"Untagged":{"kind":{"Discriminant":[self.ty(2)["Untagged"]["Adt"],tag]},"ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},target]);
        let test = |labels: Value, default: Value| json!({"Switch":{"data":{"scrutinee":{"Discriminant":self.place(2)},"branches":labels,"fallback":default},"branches":branches}});
        let some = if *s[0] == test(json!([disc(0, 0), disc(1, 1)]), Value::Null) {
            1
        } else {
            checked(*s[0] == test(json!([disc(1, 0)]), json!(1)))?;
            0
        };
        let payload = project(self.place(2), json!({"Field":[1,0]}), &char_ty());
        if !self.scratch.is_empty() {
            checked(block(&branches[1 - some])?.is_empty())?;
            return self.peek_range(&branches[some], payload, &s[1..]);
        }
        Ok((
            self.peek_arm(
                &continue_with(&branches[some], &s[1..])?,
                ty,
                Some(&payload),
                true,
            )?,
            self.peek_arm(
                &continue_with(&branches[1 - some], &s[1..])?,
                ty,
                None,
                false,
            )?,
        ))
    }
    fn peek_extract(&self, k: &Value, dst: usize, arg: usize) -> Result<Arm> {
        let call = &k["Call"];
        let args = call["call"]["args"].as_array().ok_or(REJECT)?;
        checked(
            *self.ty(dst) == char_ty()
                && (1..=2).contains(&args.len())
                && args[0] == json!({"Move":self.place(arg)})
                && *k
                    == json!({"Call":{"dest":self.place(dst),"call":{"func":{"Regular":func(call)},"args":args,"safety":"Inherit"},"on_unwind":call["on_unwind"]}}),
        )?;
        self.peek_unwrap(func(call), arg, args.len() == 2)?;
        self.cleanup(&call["on_unwind"], true)?;
        if args.len() == 1 {
            Ok(Arm::Unwrap)
        } else {
            Ok(Arm::Literal(literal(&args[1])?))
        }
    }
    pub(super) fn peek(mut self, s: &[&Value]) -> Result<c::Function> {
        let cursor = s
            .iter()
            .find_map(|k| local(&k["Call"]["dest"]).ok())
            .ok_or(REJECT)?;
        checked(
            (3..=5).contains(&cursor)
                && self.slots.len() > cursor + 1
                && *s[0] == json!({"StorageLive":0}),
        )?;
        let view = cursor + 1;
        let loan = cursor - 1;
        let option = if cursor == 3 { 0 } else { cursor - 2 };
        let mut seq = s[1..].iter().copied();
        // LLBC hoists two temporary range-check results. Their cleanup
        // order is part of every method call and every switch exit.
        if cursor == 4 && s.get(1).is_some_and(|k| **k == json!({"StorageLive":6})) {
            checked(self.slots.len() == 8 && *self.ty(0) == boolean())?;
            for i in [6, 7] {
                checked(
                    *self.ty(i) == boolean()
                        && self.slots[i]["mutable"] == true
                        && seq.next() == Some(&json!({"StorageLive":i})),
                )?;
                self.scratch.insert(i);
            }
        }
        for n in 2..=view {
            checked(seq.next() == Some(&json!({"StorageLive":n})))?;
        }
        checked(seq.next() == Some(&self.reborrow(view, 1, "Shared")?))?;
        let chars = seq.next().ok_or(REJECT)?;
        self.call(chars, cursor, &[view])?;
        checked(
            seq.next() == Some(&self.reference(loan, self.place(cursor), "TwoPhaseMut")?)
                && seq.next() == Some(&json!({"StorageDead":view})),
        )?;
        let next = seq.next().ok_or(REJECT)?;
        self.call(next, option, &[loan])?;
        let back = self.peek_cursor(cursor, option, func(&chars["Call"]), func(&next["Call"]))?;
        let ty = if option == 0 {
            Type::Option(OptionPayload::String)
        } else if *self.ty(0) == boolean() {
            Type::Bool
        } else if *self.ty(0) == word("U32") {
            WORD
        } else if *self.ty(0) == char_ty() {
            Type::String
        } else {
            return Err(REJECT.into());
        };
        let rest = seq.collect::<Vec<_>>();
        if cursor == 3 {
            checked(self.slots.len() == 5)?;
            self.peek_tail(&rest, &[3, 2, 1])?;
            return Ok(build(ty, back, Arm::Some, Arm::None));
        }
        let first = *rest.first().ok_or(REJECT)?;
        if cursor == 5 && first.get("Assign").is_some() {
            checked(
                self.slots.len() == 7
                    && ty == Type::Bool
                    && rest.len() >= 3
                    && *first == self.reference(2, self.place(3), "Shared")?
                    && *rest[1] == json!({"StorageDead":4}),
            )?;
            self.call(rest[2], 0, &[2])?;
            let positive = self.peek_predicate(func(&rest[2]["Call"]))?;
            self.peek_tail(&rest[3..], &[5, 3, 2, 1])?;
            return Ok(build(ty, back, Arm::Bool(positive), Arm::Bool(!positive)));
        }
        checked(*first == json!({"StorageDead":loan}))?;
        let s = &rest[1..];
        checked(self.scratch.is_empty() || s.first().is_some_and(|k| k.get("Switch").is_some()))?;
        let (present, absent) = if cursor == 4
            && s.first().is_some_and(|k| k.get("Switch").is_some())
        {
            self.peek_match(s, ty)?
        } else if cursor == 4 {
            checked(self.slots.len() == 6 && ty == Type::String && !s.is_empty())?;
            self.peek_tail(&s[1..], &[4, 2, 1])?;
            (Arm::Current, self.peek_extract(s[0], 0, 2)?)
        } else {
            checked(self.slots.len() == 7 && s.len() >= 3 && *s[1] == json!({"StorageDead":3}))?;
            self.peek_tail(&s[3..], &[5, 2, 1])?;
            let mut fallback = self.peek_extract(s[0], 2, 3)?;
            let present = self.peek_read(s[2], 2, ty)?;
            if let (Arm::Test(op, rhs), Arm::Literal(lhs)) = (&present, &fallback) {
                fallback = match op {
                    Comparison::Equal => Arm::Bool(lhs == rhs),
                    Comparison::NotEqual => Arm::Bool(lhs != rhs),
                    _ => return Err(REJECT.into()),
                }
            }
            (present, fallback)
        };
        Ok(build(ty, back, present, absent))
    }
}
