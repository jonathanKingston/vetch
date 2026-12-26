//! Symbolically execute only the scalar values and loans used for construction.
//! The owner is never observable by a host. Both sides of a conditional must
//! leave exactly the same storage, pending loans and initialized locals.
use super::*;

fn literal(raw: &Value) -> Result<u32> {
    let n = raw["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|n| n.parse::<u32>().ok())
        .ok_or(BAD)?;
    if *raw
        != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word()}}})
    {
        return Err(BAD.into());
    }
    Ok(n)
}

impl State {
    fn put(&mut self, id: usize, value: Binding) -> Result<()> {
        if !self.live.contains(&id) || self.values.insert(id, value).is_some() {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn take(&mut self, id: usize) -> Result<Binding> {
        self.values.remove(&id).ok_or_else(|| BAD.into())
    }
    fn settled(&self) -> bool {
        !self.values.values().any(|b| {
            matches!(
                b,
                Binding::Counter
                    | Binding::Increment(_)
                    | Binding::Test(Condition::Above(_))
                    | Binding::TextLoan
                    | Binding::ProductLoan(_)
                    | Binding::HelperLoan
            )
        })
    }
}

impl Frame<'_, '_> {
    pub(super) fn sequence(
        &self,
        steps: &[&Value],
        state: &mut State,
        edits: &mut Vec<Edit>,
    ) -> Result<()> {
        for &step in steps {
            if !step.as_object().is_some_and(|m| m.len() == 1) {
                return Err(BAD.into());
            }
            if let Some(raw) = step.get("StorageLive") {
                let id = index(raw)?;
                if id >= self.rows.len() || !state.live.insert(id) {
                    return Err(BAD.into());
                }
            } else if let Some(raw) = step.get("StorageDead") {
                let id = index(raw)?;
                if !state.live.remove(&id)
                    || state.owners.contains(&id)
                    || matches!(
                        state.values.remove(&id),
                        Some(
                            Binding::TextLoan
                                | Binding::ProductLoan(_)
                                | Binding::HelperLoan
                                | Binding::Increment(_)
                        )
                    )
                {
                    return Err(BAD.into());
                }
            } else if let Some(raw) = step.get("Borrowck") {
                let place = &raw["FakeRead"];
                if *raw != json!({"FakeRead":place})
                    || !matches!(
                        state.values.get(&self.local(place)?),
                        Some(Binding::Text | Binding::Product)
                    )
                {
                    return Err(BAD.into());
                }
            } else if let Some(raw) = step.get("Call") {
                self.call(raw, state, edits)?;
            } else if let Some(raw) = step.get("Assign") {
                let [dest, value] = raw.as_array().ok_or(BAD)?.as_slice() else {
                    return Err(BAD.into());
                };
                self.assign(dest, value, state, edits)?;
            } else if let Some(switch) = step.get("Switch") {
                let moved = &switch["data"]["scrutinee"]["Value"]["Move"];
                let [yes, no] = switch["branches"].as_array().ok_or(BAD)?.as_slice() else {
                    return Err(BAD.into());
                };
                let data = json!({"scrutinee":{"Value":{"Move":moved}},"branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean()}},1]],"fallback":0});
                let Binding::Test(condition) = state.take(self.local(moved)?)? else {
                    return Err(BAD.into());
                };
                if *switch != json!({"data":data,"branches":[yes,no]}) || !state.settled() {
                    return Err(BAD.into());
                }
                let (mut positive, mut negative) = (vec![], vec![]);
                let mut other = state.clone();
                self.sequence(&kinds(yes)?, state, &mut positive)?;
                self.sequence(&kinds(no)?, &mut other, &mut negative)?;
                if *state != other || !state.settled() {
                    return Err(BAD.into());
                }
                edits.push(Edit::If(condition, positive, negative));
            } else if step.get("Drop").is_some() && state.settled() {
                self.drop_owner(step, state)?;
            } else {
                return Err(BAD.into());
            }
        }
        Ok(())
    }

    fn field(&self, n: usize, ty: &Value) -> Result<Value> {
        let owner = self.product.ok_or(BAD)?;
        let deref = json!({"kind":{"Projection":[slot(1,self.ty(1)?),"Deref"]},"ty":owner});
        Ok(json!({"kind":{"Projection":[deref,{"Field":[null,n]}]},"ty":ty}))
    }

    fn assign(
        &self,
        dest: &Value,
        value: &Value,
        state: &mut State,
        edits: &mut Vec<Edit>,
    ) -> Result<()> {
        if dest["kind"].get("Projection").is_some() {
            let input = &value["Use"][0]["Move"];
            let Binding::Increment(n) = state.take(self.local(input)?)? else {
                return Err(BAD.into());
            };
            if *dest != self.field(1, &word())?
                || *value != json!({"Use":[{"Move":input},"Yes"]})
                || !state.settled()
            {
                return Err(BAD.into());
            }
            edits.push(Edit::Add(n));
            return Ok(());
        }
        let id = self.local(dest)?;
        let ty = self.ty(id)?;
        if !value.as_object().is_some_and(|v| v.len() == 1) {
            return Err(BAD.into());
        }
        let result = if let Some(borrow) = value.get("Ref") {
            self.reserve(id, borrow, state)?
        } else if let Some(aggregate) = value.get("Aggregate") {
            let adt = &ty["Untagged"]["Adt"];
            if self.product.is_some()
                && id == 0
                && *aggregate == json!([{"Adt":[adt,null,null]},[]])
            {
                Binding::Unit
            } else {
                let (_, fields) = nominals::product(self.context.source, ty)?;
                let [text, counter] = fields else {
                    return Err(BAD.into());
                };
                let item = &aggregate[1][0]["Move"];
                let source = self.local(item)?;
                if self.product.is_some()
                    || !state.settled()
                    || state.initial.is_some()
                    || state.owners != [source]
                    || state.take(source)? != Binding::Text
                    || &text["ty"] != self.context.string
                    || counter["ty"] != word()
                    || self.rows[id]["mutable"] != true
                    || !edits.is_empty()
                    || *aggregate
                        != json!([{"Adt":[adt,null,null]},[{"Move":item},aggregate[1][1]]])
                {
                    return Err(BAD.into());
                }
                state.initial = Some(literal(&aggregate[1][1])?);
                state.owners.insert(0, id);
                Binding::Product
            }
        } else if let Some(binary) = value.get("BinaryOp") {
            let [op, left, right] = binary.as_array().ok_or(BAD)?.as_slice() else {
                return Err(BAD.into());
            };
            let n = literal(right)?;
            if *op == "Gt"
                && *ty == boolean()
                && *left == json!({"Move":left["Move"]})
                && state.take(self.local(&left["Move"])?)? == Binding::Counter
            {
                Binding::Test(Condition::Above(n))
            } else if *op == json!({"Add":"Panic"})
                && *ty == word()
                && state.settled()
                && *left
                    == json!({"Copy":[self.field(1,&word())?,readonly_host_leaf::copy_u32(self.context.source)?]})
            {
                Binding::Increment(n)
            } else {
                return Err(BAD.into());
            }
        } else if let Some(operand) = value.get("Use").map(|u| &u[0]) {
            if *value != json!({"Use":[operand,"Yes"]}) {
                return Err(BAD.into());
            }
            if *ty == boolean() {
                let place = &operand["Copy"][0];
                let from = self.local(place)?;
                if from > self.args
                    || *operand
                        != json!({"Copy":[place,readonly_host_leaf::copy_bool(self.context.source)?]})
                {
                    return Err(BAD.into());
                }
                let Some(Binding::Test(test)) = state.values.get(&from) else {
                    return Err(BAD.into());
                };
                Binding::Test(test.clone())
            } else if *ty == word()
                && *operand
                    == json!({"Copy":[self.field(1,&word())?,readonly_host_leaf::copy_u32(self.context.source)?]})
            {
                Binding::Counter
            } else if ty == self.context.string && state.settled() {
                let moved = &operand["Move"];
                if *operand != json!({"Move":moved}) {
                    return Err(BAD.into());
                }
                if id == 0 {
                    let source = self.local(moved)?;
                    if state.owners.last() != Some(&source) || state.take(source)? != Binding::Text
                    {
                        return Err(BAD.into());
                    }
                } else {
                    let base = &moved["kind"]["Projection"][0];
                    let owner = self.local(base)?;
                    if state.owners != [owner]
                        || state.take(owner)? != Binding::Product
                        || *moved
                            != json!({"kind":{"Projection":[base,{"Field":[null,0]}]},"ty":ty})
                    {
                        return Err(BAD.into());
                    }
                    state.owners.push(id);
                }
                Binding::Text
            } else {
                return Err(BAD.into());
            }
        } else {
            return Err(BAD.into());
        };
        state.put(id, result)
    }

    fn reserve(&self, id: usize, borrow: &Value, state: &mut State) -> Result<Binding> {
        let place = &borrow["place"];
        let kind = borrow["kind"].as_str().ok_or(BAD)?;
        if *borrow != json!({"place":place,"kind":kind,"ptr_metadata":borrow["ptr_metadata"]}) {
            return Err(BAD.into());
        }
        let checked: l::Borrow = serde_json::from_value(borrow.clone()).map_err(|_| BAD)?;
        if kind == "Shared" {
            self.reference(id, self.context.view, "Shared")?;
            if place["kind"].get("Global").is_some() {
                let literal = promoted_str::literal(&checked, &self.context.records)?;
                return Ok(Binding::View(View::Literal(literal.into())));
            }
            promoted_str::reborrow(&checked)?;
            let from = self.local(&place["kind"]["Projection"][0])?;
            let Some(Binding::View(part)) = state.values.get(&from) else {
                return Err(BAD.into());
            };
            return Ok(Binding::View(part.clone()));
        }
        crate::llbc_storage_plan::validate_unit_metadata(&checked)?;
        if kind == "Mut" && state.settled() {
            let owner = self.local(place)?;
            self.reference(id, self.ty(owner)?, "Mut")?;
            if state.values.get(&owner) != Some(&Binding::Product) {
                return Err(BAD.into());
            }
            return Ok(Binding::ProductLoan(owner));
        }
        if kind != "TwoPhaseMut" {
            return Err(BAD.into());
        }
        if place["kind"]["Projection"][1] == "Deref" {
            let base = &place["kind"]["Projection"][0];
            let Binding::ProductLoan(owner) = state.take(self.local(base)?)? else {
                return Err(BAD.into());
            };
            self.reference(id, self.ty(owner)?, "Mut")?;
            if *place != json!({"kind":{"Projection":[base,"Deref"]},"ty":self.ty(owner)?}) {
                return Err(BAD.into());
            }
            return Ok(Binding::HelperLoan);
        }
        self.reference(id, self.context.string, "Mut")?;
        if !state.settled() {
            return Err(BAD.into());
        }
        if self.product.is_some() {
            if *place != self.field(0, self.context.string)?
                || state.values.get(&1) != Some(&Binding::HelperReceiver)
            {
                return Err(BAD.into());
            }
        } else {
            let owner = self.local(place)?;
            if self.rows[owner]["mutable"] != true
                || state.owners.last() != Some(&owner)
                || state.values.get(&owner) != Some(&Binding::Text)
            {
                return Err(BAD.into());
            }
        }
        Ok(Binding::TextLoan)
    }
}

impl Frame<'_, '_> {
    fn call(&self, site: &Value, state: &mut State, edits: &mut Vec<Edit>) -> Result<()> {
        let raw = &site["call"];
        let target = &raw["func"]["Regular"];
        let id = index(&target["kind"]["Fun"])?;
        let d = nominals::function(self.context.source, id)?;
        let dest = self.local(&site["dest"])?;
        let generics = &target["generics"];
        let arguments = raw["args"].as_array().ok_or(CALL)?;
        let regions = generics["regions"].as_array().ok_or(CALL)?;
        if *site
            != json!({"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":args(json!(regions))}},
            "args":arguments,"safety":"Inherit"},"dest":site["dest"],"on_unwind":site["on_unwind"]})
            || regions.len() != arguments.len()
        {
            return Err(CALL.into());
        }
        for region in regions {
            self.region(region)?;
        }
        self.cleanup(&site["on_unwind"], &state.owners)?;
        let context = self.context;
        if arguments.is_empty() {
            if self.product.is_some()
                || state.fresh
                || self.ty(dest)? != context.string
                || dest <= self.args
                || !state.settled()
            {
                return Err(CALL.into());
            }
            authority::inherent(d, context.string, None)?;
            state.fresh = true;
            state.owners.push(dest);
            return state.put(dest, Binding::Text);
        }
        let unit = self.ty(dest)?;
        nominals::unit(context.source, unit)?;
        let inputs = arguments
            .iter()
            .map(|arg| {
                if *arg != json!({"Move":arg["Move"]}) {
                    return Err(CALL.into());
                }
                let id = self.local(&arg["Move"])?;
                if id <= self.args {
                    return Err(CALL.into());
                }
                state.take(id)
            })
            .collect::<Result<Vec<_>>>()?;
        if !state.settled() {
            return Err(BAD.into());
        }
        match inputs.as_slice() {
            [Binding::TextLoan] => {
                authority::inherent(d, context.string, Some(unit))?;
                edits.push(Edit::Clear);
            }
            [Binding::TextLoan, Binding::View(view)] => {
                if d.item_meta.name.last().and_then(l::PathPart::ident) == Some("add_assign") {
                    authority::add_assign(context.source, d, context.string, context.view, unit)?;
                } else {
                    crate::compilation::mixed::push_declaration(
                        context.source,
                        d,
                        context.string,
                        context.view,
                        unit,
                        false,
                    )?;
                }
                edits.push(Edit::Append(view.clone()));
            }
            [Binding::HelperLoan, Binding::View(view)] if self.product.is_none() => {
                let [owner] = state.owners.as_slice() else {
                    return Err(BAD.into());
                };
                if state.values.get(owner) != Some(&Binding::Product) {
                    return Err(BAD.into());
                }
                let product = self.ty(*owner)?;
                let helper = Frame::new(context, d, Some(product))?;
                if helper.args != 2
                    || d.item_meta.attr_info.public
                    || helper.ty(0)? != unit
                    || json!(d.generics) != binders(2)
                    || d.signature
                        != nominals::signature(
                            &[
                                &loan(product, free(0), "Mut"),
                                &loan(context.view, free(1), "Shared"),
                            ],
                            unit,
                        )
                {
                    return Err(CALL.into());
                }
                helper.reference(1, product, "Mut")?;
                helper.reference(2, context.view, "Shared")?;
                let mut local = State {
                    live: BTreeSet::from([1, 2]),
                    values: BTreeMap::from([
                        (1, Binding::HelperReceiver),
                        (2, Binding::View(view.clone())),
                    ]),
                    ..State::default()
                };
                helper.run(&mut local, edits)?;
            }
            _ => return Err(CALL.into()),
        }
        state.put(dest, Binding::Unit)
    }
}
