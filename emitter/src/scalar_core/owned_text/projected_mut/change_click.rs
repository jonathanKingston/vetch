//! Original Change and Click caller schedules. It grants no public access.
use super::*;
use crate::scalar_core::{
    RecordContext,
    optional_records::observer,
    readonly_host_leaf::{self, Input, Output},
    vectors::bounded_map::{indexed_removal, set_all},
};

const CALLER: &str =
    "event action requires its original closed selector, mutation and Apply schedule";

#[derive(Clone, Copy)]
pub(crate) struct Authority {
    pub(crate) caller: l::Id,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) model_field: usize,
    pub(crate) closest: l::Id,
    pub(crate) matches: l::Id,
    pub(crate) target: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) id_change: l::Id,
    pub(crate) primary: l::Id,
    pub(crate) by_id: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Call {
    pub(crate) site: l::Id,
    pub(crate) function: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Selected {
    pub(crate) selector: String,
    pub(crate) call: Call,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ModelCall {
    pub(crate) capture: l::Id,
    pub(crate) reserve: l::Id,
    pub(crate) mutation: Call,
    pub(crate) apply: Call,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct TargetCall {
    pub(crate) selected: Selected,
    pub(crate) target: Call,
    pub(crate) target_selector: String,
    pub(crate) target_switch: l::Id,
    /// Only the loan and mutation are Some-only. `apply` is the joined call;
    /// the None predecessor supplies `false`.
    pub(crate) on_some: ModelCall,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Change {
    pub(crate) closest: Selected,
    pub(crate) checked: Call,
    pub(crate) all: ModelCall,
    pub(crate) one: TargetCall,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Click {
    pub(crate) matches: Selected,
    pub(crate) clear: ModelCall,
    pub(crate) destroy: TargetCall,
}

struct Body<'a> {
    source: &'a l::Source,
    authority: Authority,
    raw: &'a Value,
    slots: &'a [Value],
    bound: u64,
    unit: &'a Value,
    app: &'a Value,
    event: &'a Value,
    model: Value,
    bool_copy: Value,
    u32_copy: Value,
}
struct Selection<'a> {
    observed: Selected,
    result: &'a Value,
    receiver: l::Id,
    selector: l::Id,
    literal: l::Id,
}
struct Loan<'a> {
    project: l::Id,
    reserve: l::Id,
    captured: l::Id,
    activated: l::Id,
    operand: &'a Value,
}

pub(crate) fn check_change(
    source: &l::Source,
    records: &RecordContext<'_>,
    authority: Authority,
    checked: l::Id,
) -> Result<Change> {
    let body = Body::new(source, authority)?;
    let all = set_all::check(source, authority.primary)?;
    let one = indexed_removal::change::change(source, authority.id_change)?;
    indexed_removal::change::wrapper(source, authority.by_id, &one, false)?;
    if nominal(&body.model)? != all.model || nominal(&body.model)? != one.model {
        return Err(CALLER.into());
    }
    let target_selector = body.observers(records)?;
    let rows = sequence(&body.raw["body"])?;
    if rows.len() != 27 {
        return Err(CALLER.into());
    }
    let closest = body.selector(&rows[1..9], records, authority.closest)?;
    let (none, some) = body.option_arms(&rows[11], closest.result)?;
    if !sequence(none)?.is_empty() {
        return Err(CALLER.into());
    }
    let element = body.option_payload(&closest.result["ty"])?;
    let closest_leaf = lookup(source, records, authority.closest)?;
    if closest_leaf.receiver != authority.event || closest_leaf.element != nominal(&element)? {
        return Err(CALLER.into());
    }
    let checked_leaf = leaf(source, records, checked)?;
    if checked_leaf.receiver != nominal(&element)?
        || checked_leaf.result != Output::ScalarBool
        || !matches!(checked_leaf.arguments.as_slice(), [Input::ReceiverField(_)])
    {
        return Err(CALLER.into());
    }
    let (checked, all) = body.toggle_all(sequence(some)?, &closest, &element, checked)?;
    let local = body.local(closest.result)?;
    lives([
        (&rows[0], "StorageLive", 0),
        (&rows[9], "StorageDead", closest.selector),
        (&rows[10], "StorageDead", closest.receiver),
        (&rows[12], "StorageDead", closest.literal),
        (&rows[13], "StorageDead", local),
    ])?;
    let selected = body.selector(&rows[14..22], records, authority.matches)?;
    let changed = body.targeted(&rows[22], selected, target_selector)?;
    body.exit(&rows[23..27], &[condition_local(&rows[22])?, 2, 1])?;
    Ok(Change {
        closest: closest.observed,
        checked,
        all,
        one: changed,
    })
}

pub(crate) fn check_click(
    source: &l::Source,
    records: &RecordContext<'_>,
    authority: Authority,
) -> Result<Click> {
    let body = Body::new(source, authority)?;
    let clear = indexed_removal::clear(source, authority.primary)?;
    let change = indexed_removal::change::change(source, authority.id_change)?;
    indexed_removal::change::wrapper(source, authority.by_id, &change, true)?;
    if nominal(&body.model)? != clear.model || nominal(&body.model)? != change.model {
        return Err(CALLER.into());
    }
    let target_selector = body.observers(records)?;
    let rows = sequence(&body.raw["body"])?;
    if rows.len() != 37 {
        return Err(CALLER.into());
    }
    lives([(&rows[0], "StorageLive", 0)])?;
    let first = body.selector(&rows[1..9], records, authority.matches)?;
    let (yes, no) = bool_arms(&rows[9], first.result)?;
    if !sequence(yes)?.is_empty() {
        return Err(CALLER.into());
    }
    let skipped = sequence(no)?;
    if skipped.len() != 17 {
        return Err(CALLER.into());
    }
    first.ends(&skipped[..3])?;
    let second = body.selector(&skipped[3..11], records, authority.matches)?;
    let first_result = body.local(first.result)?;
    let second_result = body.local(second.result)?;
    let destroy = body.targeted(&skipped[11], second, target_selector)?;
    body.exit(&skipped[12..], &[second_result, first_result, 2, 1])?;
    first.ends(&rows[10..13])?;
    let loan = body.model_loan(&rows[16], &rows[17])?;
    let mutation = body.call(
        &rows[18],
        authority.primary,
        &[moved(loan.operand)],
        &boolean_ty(),
        1,
    )?;
    let changed = body.result(&rows[18])?;
    let changed_id = body.local(changed)?;
    body.fake_read(&rows[20], changed)?;
    lives([
        (&rows[13], "StorageLive", changed_id),
        (&rows[14], "StorageLive", loan.activated),
        (&rows[15], "StorageLive", loan.captured),
        (&rows[19], "StorageDead", loan.activated),
        (&rows[21], "StorageDead", loan.captured),
    ])?;
    let apply = body.apply(&rows[22..31], changed)?;
    body.unit_result(&rows[31])?;
    body.exit(&rows[32..], &[changed_id, first_result, 2, 1])?;
    Ok(Click {
        matches: first.observed,
        clear: loan.witness(mutation, apply),
        destroy,
    })
}

impl<'a> Body<'a> {
    fn new(source: &'a l::Source, authority: Authority) -> Result<Self> {
        let decl = declared(source, authority.caller)?;
        let raw = &decl.body["Structured"];
        let slots = sequence_key(&raw["locals"]["locals"])?;
        let unit = local_type(slots, 0)?;
        let bound = raw["bound_body_regions"].as_u64().ok_or(CALLER)?;
        let app = reference(local_type(slots, 1)?, "Mut", bound)?;
        let event = reference(local_type(slots, 2)?, "Shared", bound)?;
        if source.has_errors
            || source.charon_version != "0.1.343"
            || source.translated.preset != "Aeneas"
            || !unit_type(unit)
            || raw["locals"]["arg_count"] != 2
            || nominal(app)? != authority.app
            || nominal(event)? != authority.event
            || record(source, app)?.def_id != authority.app
            || record(source, event)?.def_id != authority.event
        {
            return Err(CALLER.into());
        }
        source.translated.pointer_width()?;
        signature(
            decl,
            &[formal(0, app, "Mut"), formal(1, event, "Shared")],
            unit,
            two_late_bound_regions(),
        )?;
        let mut ids = std::collections::BTreeMap::new();
        schedule::count_statement_ids(&raw["body"], &mut ids);
        let mut live_slots = BTreeSet::new();
        if ids.values().any(|count| *count != 1)
            || !unique_live_slots(&raw["body"], &mut live_slots)
        {
            return Err(CALLER.into());
        }
        let model = record_field(source, app, authority.model_field)?;
        record(source, &model)?;
        signature(
            declared(source, authority.apply)?,
            &[formal(0, app, "Shared"), boolean_ty()],
            unit,
            one_region(),
        )?;
        Ok(Self {
            source,
            authority,
            raw,
            slots,
            bound,
            unit,
            app,
            event,
            model,
            bool_copy: readonly_host_leaf::copy_bool(source)?,
            u32_copy: readonly_host_leaf::copy_u32(source)?,
        })
    }

    fn toggle_all(
        &self,
        rows: &'a [Value],
        closest: &Selection<'a>,
        element: &Value,
        checked: l::Id,
    ) -> Result<(Call, ModelCall)> {
        if rows.len() != 34 {
            return Err(CALLER.into());
        }
        let element_result = &rows[1]["kind"]["Assign"][0];
        let payload = self.some_payload(closest.result, element)?;
        let item = self.local(element_result)?;
        self.assignment(
            &rows[1],
            element_result,
            &json!({"Use":[moved(&payload),"Yes"]}),
        )?;
        let loan = self.model_loan(&rows[5], &rows[6])?;
        let element_loan = self.borrow(&rows[9], "Shared", "Shared", element_result, element)?;
        let checked_result = self.result(&rows[10])?;
        let checked_result_id = self.local(checked_result)?;
        let is_checked = self.call(&rows[10], checked, &[moved(element_loan)], &boolean_ty(), 1)?;
        let mutation = self.call(
            &rows[12],
            self.authority.primary,
            &[moved(loan.operand), moved(checked_result)],
            &boolean_ty(),
            1,
        )?;
        let changed = self.result(&rows[12])?;
        let changed_id = self.local(changed)?;
        let element_loan_id = self.local(element_loan)?;
        let option_id = self.local(closest.result)?;
        self.fake_read(&rows[15], changed)?;
        lives([
            (&rows[0], "StorageLive", item),
            (&rows[2], "StorageLive", changed_id),
            (&rows[3], "StorageLive", loan.activated),
            (&rows[4], "StorageLive", loan.captured),
            (&rows[7], "StorageLive", checked_result_id),
            (&rows[8], "StorageLive", element_loan_id),
            (&rows[11], "StorageDead", element_loan_id),
            (&rows[13], "StorageDead", checked_result_id),
            (&rows[14], "StorageDead", loan.activated),
            (&rows[16], "StorageDead", loan.captured),
        ])?;
        let apply = self.apply(&rows[17..26], changed)?;
        self.unit_result(&rows[26])?;
        self.exit(
            &rows[27..],
            &[changed_id, item, closest.literal, option_id, 2, 1],
        )?;
        Ok((is_checked, loan.witness(mutation, apply)))
    }

    fn targeted(
        &self,
        dispatch: &'a Value,
        selected: Selection<'a>,
        target_selector: String,
    ) -> Result<TargetCall> {
        let (yes, no) = bool_arms(dispatch, selected.result)?;
        let rows = sequence(yes)?;
        let empty = sequence(no)?;
        if rows.len() != 23 || empty.len() != 4 {
            return Err(CALLER.into());
        }
        selected.ends(&rows[..3])?;
        selected.ends(&empty[..3])?;
        self.unit_result(&empty[3])?;

        let event_ref = local_type(self.slots, 2)?;
        let origin = dereference(2, event_ref, self.event);
        let event = self.borrow(&rows[6], "Shared", "Shared", &origin, self.event)?;
        let option_id = l::option_schema::identify(self.source)?.ok_or(CALLER)?;
        let wanted = u32_ty();
        let option = tag(
            json!({"Adt":{"id":option_id,"builtin":null,"generics":arguments(json!([]),json!([wanted]))}}),
        );
        let target = self.call(&rows[7], self.authority.target, &[moved(event)], &option, 1)?;
        let id_value = self.result(&rows[7])?;
        let local = self.local(id_value)?;
        let event_id = self.local(event)?;
        let (none, some) = self.option_arms(&rows[9], id_value)?;
        let [default] = sequence(none)? else {
            return Err(CALLER.into());
        };
        let changed = &default["kind"]["Assign"][0];
        let changed_id = self.local(changed)?;
        if changed["ty"] != boolean_ty() {
            return Err(CALLER.into());
        }
        self.assignment(default, changed, &json!({"Use":[bool_value(false),"Yes"]}))?;
        self.fake_read(&rows[10], changed)?;
        lives([
            (&rows[3], "StorageLive", changed_id),
            (&rows[4], "StorageLive", local),
            (&rows[5], "StorageLive", event_id),
            (&rows[8], "StorageDead", event_id),
            (&rows[11], "StorageDead", local),
            (&rows[22], "StorageDead", changed_id),
        ])?;
        let arm = sequence(some)?;
        if arm.len() != 13 {
            return Err(CALLER.into());
        }
        let selected_id = &arm[1]["kind"]["Assign"][0];
        let chosen = self.local(selected_id)?;
        let payload = self.some_payload(id_value, &wanted)?;
        self.copy(&arm[1], selected_id, &payload, &self.u32_copy)?;
        let loan = self.model_loan(&arm[4], &arm[5])?;
        let passed = &arm[7]["kind"]["Assign"][0];
        let actual = self.local(passed)?;
        self.copy(&arm[7], passed, selected_id, &self.u32_copy)?;
        let mutation = self.call(
            &arm[8],
            self.authority.by_id,
            &[moved(loan.operand), moved(passed)],
            &boolean_ty(),
            1,
        )?;
        if self.result(&arm[8])? != changed {
            return Err(CALLER.into());
        }
        lives([
            (&arm[0], "StorageLive", chosen),
            (&arm[2], "StorageLive", loan.activated),
            (&arm[3], "StorageLive", loan.captured),
            (&arm[6], "StorageLive", actual),
            (&arm[9], "StorageDead", actual),
            (&arm[10], "StorageDead", loan.activated),
            (&arm[11], "StorageDead", loan.captured),
            (&arm[12], "StorageDead", chosen),
        ])?;
        let apply = self.apply(&rows[12..21], changed)?;
        self.unit_result(&rows[21])?;
        Ok(TargetCall {
            selected: selected.observed,
            target,
            target_selector,
            target_switch: site_id(&rows[9])?,
            on_some: loan.witness(mutation, apply),
        })
    }

    fn observers(&self, records: &RecordContext<'_>) -> Result<String> {
        let auth = self.authority;
        let first = declared(self.source, auth.matches)?;
        let second = declared(self.source, auth.target)?;
        let str_type = &first.signature["inputs"][1]["Untagged"]["Ref"][1];
        if lookup(self.source, records, auth.closest)?.receiver != auth.event {
            return Err(CALLER.into());
        }
        if !promoted_str::is_str(parse_type(str_type)?.get()) {
            return Err(CALLER.into());
        }
        signature(
            first,
            &[
                formal(0, self.event, "Shared"),
                formal(1, str_type, "Shared"),
            ],
            &boolean_ty(),
            two_late_bound_regions(),
        )?;
        let option = tag(
            json!({"Adt":{"id":l::option_schema::identify(self.source)?.ok_or(CALLER)?,
            "builtin":null,"generics":arguments(json!([]),json!([u32_ty()]))}}),
        );
        signature(
            second,
            &[formal(0, self.event, "Shared")],
            &option,
            one_region(),
        )?;
        let lower = |decl: &l::Declaration, is_presence: bool| -> Result<String> {
            let l::Body::Structured(typed) =
                serde_json::from_value(decl.body.clone()).map_err(|_| CALLER)?
            else {
                return Err(CALLER.into());
            };
            let plan = observer::check(&typed, &decl.body, records)?.ok_or(CALLER)?;
            if plan.ignored_payload.is_some() != is_presence {
                return Err(CALLER.into());
            }
            let raw = &decl.body["Structured"];
            let rows = sequence(&raw["body"])?;
            let slots = sequence_key(&raw["locals"]["locals"])?;
            let call = rows
                .iter()
                .position(|row| row["kind"].get("Call").is_some())
                .ok_or(CALLER)?;
            let raw_call = &rows[call]["kind"]["Call"];
            if raw_call["call"]["func"]["Regular"]["kind"]["Fun"] != auth.closest {
                return Err(CALLER.into());
            }
            let [event, selector] = sequence_key(&raw_call["call"]["args"])? else {
                return Err(CALLER.into());
            };
            let event = &event["Move"];
            let selector = &selector["Move"];
            let event_ty = local_type(slots, 1)?;
            let receiver = dereference(1, event_ty, self.event);
            let event_ref = rows[..call]
                .iter()
                .find(|row| row["kind"]["Assign"][0] == *event)
                .ok_or(CALLER)?;
            let literal = rows[..call]
                .iter()
                .find(|row| row["kind"]["Assign"][0] == *selector)
                .ok_or(CALLER)?;
            let (_, event_src, event_pointer) = borrow(event_ref, "Shared")?;
            let scope = raw["bound_body_regions"].as_u64().ok_or(CALLER)?;
            if *event_src != receiver
                || *event_pointer != thin(self.unit)
                || reference(&event["ty"], "Shared", scope)? != self.event
            {
                return Err(CALLER.into());
            }
            let sel_source = str_reborrow(literal, selector, scope)?;
            if is_presence {
                if sel_source != local_place(2, local_type(slots, 2)?) {
                    return Err(CALLER.into());
                }
                return Ok(String::new());
            }
            let original = rows[..call]
                .iter()
                .find(|row| row["kind"]["Assign"][0] == sel_source)
                .ok_or(CALLER)?;
            Ok(promoted_literal(original, records)?.into())
        };
        lower(first, true)?;
        lower(second, false)
    }

    fn selector(
        &self,
        rows: &'a [Value],
        records: &RecordContext<'_>,
        target: l::Id,
    ) -> Result<Selection<'a>> {
        let [
            result_live,
            receiver_live,
            event_borrow,
            selector_live,
            literal_live,
            literal,
            reborrow,
            call,
        ] = rows
        else {
            return Err(CALLER.into());
        };
        let event = self.borrow(
            event_borrow,
            "Shared",
            "Shared",
            &dereference(2, local_type(self.slots, 2)?, self.event),
            self.event,
        )?;
        let origin = &literal["kind"]["Assign"][0];
        let argument = &reborrow["kind"]["Assign"][0];
        if str_reborrow(reborrow, argument, self.bound)? != *origin {
            return Err(CALLER.into());
        }
        let content = promoted_literal(literal, records)?;
        let destination = self.result(call)?;
        let result = self.call(
            call,
            target,
            &[moved(event), moved(argument)],
            &destination["ty"],
            2,
        )?;
        if target == self.authority.matches && destination["ty"] != boolean_ty() {
            return Err(CALLER.into());
        }
        let receiver = self.local(event)?;
        let literal = self.local(origin)?;
        let selector = self.local(argument)?;
        lives([
            (result_live, "StorageLive", self.local(destination)?),
            (receiver_live, "StorageLive", receiver),
            (selector_live, "StorageLive", selector),
            (literal_live, "StorageLive", literal),
        ])?;
        Ok(Selection {
            observed: Selected {
                selector: content.into(),
                call: result,
            },
            result: destination,
            receiver,
            selector,
            literal,
        })
    }

    fn model_loan(&self, capture: &'a Value, reserve: &'a Value) -> Result<Loan<'a>> {
        let app = dereference(1, local_type(self.slots, 1)?, self.app);
        let field = json!({"kind":{"Projection":[app,{"Field":[null,self.authority.model_field]}]},"ty":self.model});
        let reserved = self.borrow(capture, "Mut", "Mut", &field, &self.model)?;
        let captured = self.local(reserved)?;
        let activated = self.borrow(
            reserve,
            "TwoPhaseMut",
            "Mut",
            &dereference(captured, &reserved["ty"], &self.model),
            &self.model,
        )?;
        if reserved["ty"] == activated["ty"] {
            return Err(CALLER.into());
        }
        Ok(Loan {
            project: site_id(capture)?,
            reserve: site_id(reserve)?,
            captured,
            activated: self.local(activated)?,
            operand: activated,
        })
    }

    fn apply(&self, rows: &'a [Value], changed: &Value) -> Result<Call> {
        let [
            result_live,
            loan_live,
            borrow,
            copy_live,
            copy,
            call,
            copy_dead,
            loan_dead,
            result_dead,
        ] = rows
        else {
            return Err(CALLER.into());
        };
        let app = self.borrow(
            borrow,
            "Shared",
            "Shared",
            &dereference(1, local_type(self.slots, 1)?, self.app),
            self.app,
        )?;
        let saved = &copy["kind"]["Assign"][0];
        self.copy(copy, saved, changed, &self.bool_copy)?;
        let done = self.call(
            call,
            self.authority.apply,
            &[moved(app), moved(saved)],
            self.unit,
            1,
        )?;
        let [result, loan, copy] = [
            self.local(self.result(call)?)?,
            self.local(app)?,
            self.local(saved)?,
        ];
        lives([
            (result_live, "StorageLive", result),
            (loan_live, "StorageLive", loan),
            (copy_live, "StorageLive", copy),
            (copy_dead, "StorageDead", copy),
            (loan_dead, "StorageDead", loan),
            (result_dead, "StorageDead", result),
        ])?;
        Ok(done)
    }
    fn call(
        &self,
        row: &Value,
        target: l::Id,
        args: &[Value],
        result: &Value,
        regions: usize,
    ) -> Result<Call> {
        let call = typed_call(row)?;
        let original = &row["kind"]["Call"];
        if host_window::target(&call) != target
            || original["call"]["args"] != json!(args)
            || self.result(row)?["ty"] != *result
            || !host_window::call_arguments(&call, regions, self.bound)
        {
            return Err(CALLER.into());
        }
        self.local(self.result(row)?)?;
        let [event_end, app_end, resume] = sequence(&original["on_unwind"])? else {
            return Err(CALLER.into());
        };
        if resume["kind"] != "UnwindResume" {
            return Err(CALLER.into());
        }
        lives([(event_end, "StorageDead", 2), (app_end, "StorageDead", 1)])?;
        Ok(Call {
            site: site_id(row)?,
            function: target,
        })
    }
    fn result<'b>(&self, row: &'b Value) -> Result<&'b Value> {
        let result = &row["kind"]["Call"]["dest"];
        self.local(result)?;
        Ok(result)
    }
    fn local(&self, place: &Value) -> Result<l::Id> {
        let id = check_local(self.slots, place)?;
        if id <= 2 {
            return Err(CALLER.into());
        }
        Ok(id)
    }
    fn borrow<'b>(
        &self,
        row: &'b Value,
        kind: &str,
        mode: &str,
        source: &Value,
        ty: &Value,
    ) -> Result<&'b Value> {
        let (loan, from, meta) = borrow(row, kind)?;
        self.local(loan)?;
        if *from != *source
            || *meta != thin(self.unit)
            || reference(&loan["ty"], mode, self.bound)? != ty
        {
            return Err(CALLER.into());
        }
        Ok(loan)
    }
    fn copy(&self, row: &Value, dest: &Value, source: &Value, witness: &Value) -> Result<()> {
        if dest["ty"] != source["ty"] {
            return Err(CALLER.into());
        }
        self.assignment(row, dest, &json!({"Use":[{"Copy":[source,witness]},"Yes"]}))
    }
    fn assignment(&self, row: &Value, dest: &Value, value: &Value) -> Result<()> {
        self.local(dest)?;
        if row["kind"] != json!({"Assign":[dest,value]}) {
            return Err(CALLER.into());
        }
        Ok(())
    }
    fn fake_read(&self, row: &Value, place: &Value) -> Result<()> {
        self.local(place)?;
        if row["kind"] != json!({"Borrowck":{"FakeRead":place}}) {
            return Err(CALLER.into());
        }
        Ok(())
    }
    fn unit_result(&self, row: &Value) -> Result<()> {
        if row["kind"]
            != json!({"Assign":[local_place(0,self.unit),{"Aggregate":[{"Adt":[self.unit["Untagged"]["Adt"],null,null]},[]]}]})
        {
            return Err(CALLER.into());
        }
        Ok(())
    }
    fn exit(&self, rows: &[Value], ends: &[l::Id]) -> Result<()> {
        let (ret, dead) = rows.split_last().ok_or(CALLER)?;
        if ret["kind"] != "Return"
            || dead.len() != ends.len()
            || dead
                .iter()
                .zip(ends)
                .any(|(row, id)| row["kind"] != json!({"StorageDead":id}))
        {
            return Err(CALLER.into());
        }
        Ok(())
    }
    fn option_payload(&self, ty: &Value) -> Result<Value> {
        let id = l::option_schema::identify(self.source)?.ok_or(CALLER)?;
        let [payload] = sequence_key(&ty["Untagged"]["Adt"]["generics"]["types"])? else {
            return Err(CALLER.into());
        };
        if *ty
            != tag(
                json!({"Adt":{"id":id,"builtin":null,"generics":arguments(json!([]),json!([payload]))}}),
            )
        {
            return Err(CALLER.into());
        }
        Ok(payload.clone())
    }
    fn option_arms<'b>(&self, row: &'b Value, option: &Value) -> Result<(&'b Value, &'b Value)> {
        let option_ty = &option["ty"];
        self.option_payload(option_ty)?;
        let [none, some] = sequence_key(&row["kind"]["Switch"]["branches"])? else {
            return Err(CALLER.into());
        };
        let adt = &option_ty["Untagged"]["Adt"];
        let tag_value = |variant| {
            tag(json!({"kind":{"Discriminant":[adt,variant]},"ty":
            tag(json!({"Scalar":{"Integer":{"Signed":"Isize"}}}))}))
        };
        if row["kind"]["Switch"]["data"]
            != json!({
                "scrutinee":{"Discriminant":option},"branches":[[tag_value(0),0],[tag_value(1),1]],"fallback":null
            })
        {
            return Err(CALLER.into());
        }
        Ok((none, some))
    }
    fn some_payload(&self, option: &Value, want: &Value) -> Result<Value> {
        if self.option_payload(&option["ty"])? != *want {
            return Err(CALLER.into());
        }
        Ok(json!({"kind":{"Projection":[option,{"Field":[1,0]}]},"ty":want}))
    }
}

impl Selection<'_> {
    fn ends(&self, rows: &[Value]) -> Result<()> {
        let [literal, selector, receiver] = rows else {
            return Err(CALLER.into());
        };
        lives([
            (literal, "StorageDead", self.literal),
            (selector, "StorageDead", self.selector),
            (receiver, "StorageDead", self.receiver),
        ])
    }
}
impl Loan<'_> {
    fn witness(self, mutation: Call, apply: Call) -> ModelCall {
        ModelCall {
            capture: self.project,
            reserve: self.reserve,
            mutation,
            apply,
        }
    }
}
fn sequence(block: &Value) -> Result<&[Value]> {
    sequence_key(&block["statements"])
}
fn sequence_key(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or(CALLER.into())
}
fn unique_live_slots(value: &Value, slots: &mut BTreeSet<u64>) -> bool {
    match value {
        Value::Object(fields) => fields.iter().all(|(key, item)| {
            if key == "StorageLive" {
                item.as_u64().is_some_and(|id| slots.insert(id))
            } else {
                unique_live_slots(item, slots)
            }
        }),
        Value::Array(items) => items.iter().all(|item| unique_live_slots(item, slots)),
        _ => true,
    }
}
fn site_id(row: &Value) -> Result<l::Id> {
    row["id"].as_u64().map(|n| n as l::Id).ok_or(CALLER.into())
}
fn nominal(ty: &Value) -> Result<l::Id> {
    ty["Untagged"]["Adt"]["id"]
        .as_u64()
        .map(|id| id as l::Id)
        .ok_or(CALLER.into())
}
fn moved(place: &Value) -> Value {
    json!({"Move":place})
}
fn u32_ty() -> Value {
    tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}))
}
fn boolean_ty() -> Value {
    tag(json!({"Scalar":"Bool"}))
}
fn bool_value(value: bool) -> Value {
    json!({"Const":tag(json!({"kind":{"Bool":value},"ty":boolean_ty()}))})
}
fn formal(region: usize, ty: &Value, mode: &str) -> Value {
    tag(json!({"Ref":[{"Var":{"Free":region}},ty,mode]}))
}
fn one_region() -> Value {
    parameters(
        json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]),
    )
}
fn signature(decl: &l::Declaration, args: &[Value], result: &Value, generics: Value) -> Result<()> {
    if !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.opacity != "Transparent"
        || decl.src != "Normal"
        || decl.body.get("Structured").is_none()
        || serde_json::to_value(&decl.generics).ok() != Some(generics)
        || decl.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":args,"output":result})
    {
        return Err(CALLER.into());
    }
    Ok(())
}
fn lives<const N: usize>(sites: [(&Value, &str, l::Id); N]) -> Result<()> {
    if sites
        .iter()
        .any(|(row, op, id)| row["kind"] != json!({(*op):id}))
    {
        return Err(CALLER.into());
    }
    Ok(())
}
fn condition_local(row: &Value) -> Result<l::Id> {
    row["kind"]["Switch"]["data"]["scrutinee"]["Value"]["Move"]["kind"]["Local"]
        .as_u64()
        .map(|id| id as l::Id)
        .ok_or(CALLER.into())
}
fn bool_arms<'a>(row: &'a Value, result: &Value) -> Result<(&'a Value, &'a Value)> {
    let [yes, no] = sequence_key(&row["kind"]["Switch"]["branches"])? else {
        return Err(CALLER.into());
    };
    if result["ty"] != boolean_ty()
        || row["kind"]["Switch"]["data"]
            != json!({
                "scrutinee":{"Value":moved(result)},"branches":[[bool_value(false)["Const"],1]],"fallback":0
            })
    {
        return Err(CALLER.into());
    }
    Ok((yes, no))
}
fn promoted_literal<'a>(row: &Value, records: &RecordContext<'a>) -> Result<&'a str> {
    let l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) = typed_statement(row)?.kind else {
        return Err(CALLER.into());
    };
    promoted_str::literal(&borrow, records)
}
fn str_reborrow(row: &Value, dest: &Value, bound: u64) -> Result<Value> {
    let l::StatementKind::Assign(_, l::Rvalue::Ref(typed)) = typed_statement(row)?.kind else {
        return Err(CALLER.into());
    };
    promoted_str::reborrow(&typed)?;
    let place = &row["kind"]["Assign"][1]["Ref"]["place"];
    let base = &place["kind"]["Projection"][0];
    if row["kind"]["Assign"][0] != *dest
        || reference(&dest["ty"], "Shared", bound)? != &place["ty"]
        || reference(&base["ty"], "Shared", bound)? != &place["ty"]
    {
        return Err(CALLER.into());
    }
    Ok(base.clone())
}
fn lookup(
    source: &l::Source,
    records: &RecordContext<'_>,
    id: l::Id,
) -> Result<readonly_host_leaf::lookup::Producer> {
    let call = declared(source, id)?;
    if call.src == "Normal" {
        return readonly_host_leaf::lookup::checked(source, call, records);
    }
    let leaf = leaf(source, records, id)?;
    if records.readonly_host_leaves.get(&id) != Some(&leaf) {
        return Err(CALLER.into());
    }
    readonly_host_leaf::lookup::producer(records, id).ok_or_else(|| CALLER.into())
}

fn leaf(
    source: &l::Source,
    records: &RecordContext<'_>,
    id: l::Id,
) -> Result<readonly_host_leaf::Leaf> {
    readonly_host_leaf::check(source, declared(source, id)?, records)
}

#[cfg(test)]
mod tests;
