//! Rustc's closed, parameter-only format_args! expansion. Authenticate all
//! loans, display calls, arrays, moves and unwind paths before erasing the
//! formatting objects. The template and argument order come from LLBC.
use super::*;
use core_ir::{DisplayPart, UInt};

mod targets;
use targets::Targets;

const BAD: &str = "expected a closed format! of primitive parameters";
const TEMPLATE: &str = "format! requires a UTF-8 template with plain Display placeholders";
const CLEANUP: &str = "unexpected format! cleanup";
const TARGET: &str = "expected standard format! declarations and Display implementations";

fn id(x: &Value) -> Result<usize> {
    x.as_u64()
        .and_then(|i| i.try_into().ok())
        .ok_or_else(|| BAD.into())
}

pub(in crate::compilation) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    d.body["Structured"]["body"]["statements"]
        .as_array()
        .is_some_and(|steps| {
            steps.iter().any(|s| {
                let target = &s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"];
                id(target)
                    .ok()
                    .and_then(|i| source.translated.fun_decls.get(i))
                    .and_then(Option::as_ref)
                    .is_some_and(|f| targets::path(&f.item_meta.name, &["alloc", "fmt", "format"]))
            })
        })
}

fn decode(mut bytes: &[u8], mut values: &[ValueId]) -> Result<Vec<DisplayPart>> {
    let mut parts = Vec::new();
    while let Some((&tag, rest)) = bytes.split_first() {
        bytes = rest;
        match tag {
            0 if bytes.is_empty() && values.is_empty() => return Ok(parts),
            1..=127 => {
                let (text, rest) = bytes.split_at_checked(tag.into()).ok_or(TEMPLATE)?;
                parts.push(DisplayPart::Text(
                    std::str::from_utf8(text).map_err(|_| TEMPLATE)?.into(),
                ));
                bytes = rest;
            }
            0xc0 => {
                let (&v, rest) = values.split_first().ok_or(TEMPLATE)?;
                parts.push(DisplayPart::Argument(v));
                values = rest;
            }
            _ => return Err(TEMPLATE.into()),
        }
    }
    Err(TEMPLATE.into())
}

fn body() -> Value {
    json!({"Body":0})
}
fn shared(region: Value, value: &Value) -> Value {
    json!({"Untagged":{"Ref":[region,value,"Shared"]}})
}
fn typed_args(types: &[Value]) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn nominal(id: usize, region: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([region])),"builtin":null}}})
}
fn usize_ty() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}})
}
fn count(n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":["Usize",n.to_string()]}},"ty":usize_ty()}})
}
fn byte() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}})
}
fn array(ty: &Value, count: Value) -> Value {
    json!({"Untagged":{"Array":[ty,count,null]}})
}
fn projection(base: Value, field: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[base,field]},"ty":ty})
}
fn kinds(block: &Value) -> Result<Vec<Value>> {
    Ok(block["statements"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .map(|s| s["kind"].clone())
        .collect())
}

struct Frame<'a> {
    slots: &'a [Value],
    steps: std::slice::Iter<'a, Value>,
    cleanup: Vec<Value>,
    unit: Value,
}

impl Frame<'_> {
    fn local(&self, i: usize) -> Value {
        slot(i, &self.slots[i])
    }
    fn ty(&self, i: usize, ty: &Value) -> Result<()> {
        if self.slots[i]["ty"] != *ty {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn expect(&mut self, kind: Value) -> Result<()> {
        if self.steps.next() != Some(&kind) {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn live(&mut self, i: usize) -> Result<()> {
        self.expect(json!({"StorageLive":i}))
    }
    fn dead(&mut self, i: usize) -> Result<()> {
        self.expect(json!({"StorageDead":i}))
    }
    fn loan(&mut self, i: usize, place: Value) -> Result<()> {
        self.ty(i, &shared(body(), &place["ty"]))?;
        let metadata = json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":self.unit}}});
        self.expect(json!({"Assign":[self.local(i),{"Ref":{"place":place,"kind":"Shared","ptr_metadata":metadata}}]}))
    }
    fn array_loan(&mut self, i: usize, src: usize) -> Result<()> {
        self.loan(i + 1, self.local(src))?;
        self.loan(
            i,
            projection(self.local(i + 1), json!("Deref"), &self.slots[src]["ty"]),
        )
    }
    fn aggregate(&mut self, i: usize, ty: Value, items: Vec<Value>) -> Result<()> {
        self.ty(i, &ty)?;
        let constructor = if ty["Untagged"]["Array"].is_array() {
            json!({"Array":ty["Untagged"]["Array"]})
        } else {
            json!({"Adt":[ty["Untagged"]["Adt"],null,null]})
        };
        self.expect(json!({"Assign":[self.local(i),{"Aggregate":[constructor,items]}]}))
    }
    fn call(
        &mut self,
        dest: usize,
        target: usize,
        generics: Value,
        inputs: &[usize],
    ) -> Result<()> {
        let step = self.steps.next().ok_or(BAD)?;
        let unwind = &step["Call"]["on_unwind"];
        if kinds(unwind)? != self.cleanup {
            return Err(CLEANUP.into());
        }
        let args: Vec<_> = inputs
            .iter()
            .map(|i| json!({"Move":self.local(*i)}))
            .collect();
        if *step
            != json!({"Call":{"dest":self.local(dest),"on_unwind":unwind,"call":{
                "func":{"Regular":{"kind":{"Fun":target},"generics":generics}},"args":args,"safety":"Inherit"
            }}})
        {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn finish(&mut self, output: usize, targets: &Targets) -> Result<()> {
        // The final must_use consumes the String. Only its standard,
        // conditional drop glue can appear on this call's exceptional edge.
        let last = self.steps.as_slice().first().ok_or(BAD)?;
        let unwind = &last["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"];
        let mut nested = self.cleanup.clone();
        *nested.last_mut().ok_or(CLEANUP)? = json!({"UnwindTerminate":["InCleanup",{
            "id":targets.panic,"generics":args(json!([]))
        }]});
        if kinds(unwind)? != nested {
            return Err(CLEANUP.into());
        }
        self.cleanup.insert(0,json!({"Drop":{"place":self.local(output),"kind":"Conditional",
            "fn_ptr":{"kind":{"Fun":targets.drop},"generics":args(json!([body()]))},"on_unwind":unwind}}));
        self.call(
            0,
            targets.must_use,
            typed_args(std::slice::from_ref(&self.slots[0]["ty"])),
            &[output],
        )?;
        self.dead(output)?;
        if self
            .steps
            .as_slice()
            .split_last()
            .is_none_or(|(last, prefix)| {
                last != "Return" || prefix != &self.cleanup[1..self.cleanup.len() - 1]
            })
        {
            return Err(BAD.into());
        }
        Ok(())
    }
}

fn parameters(text: &Intrinsics, d: &l::Declaration, slots: &[Value]) -> Result<Vec<Type>> {
    let mut generics = nominals::binders(false);
    let mut params = Vec::new();
    let inputs = d.signature["inputs"].as_array().ok_or(BAD)?;
    for (i, t) in inputs.iter().enumerate() {
        let (ty, formal) = if t == &json!({"Untagged":{"Scalar":"Bool"}}) {
            (Type::Bool, t.clone())
        } else if t == &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) {
            (Type::UInt(UInt::U32), t.clone())
        } else if t == &json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}) {
            (Type::I32, t.clone())
        } else {
            let regions = generics["regions"].as_array_mut().ok_or(BAD)?;
            let index = regions.len();
            let raw = &t["Untagged"]["Ref"][1];
            let view: l::Untagged<l::Type> =
                serde_json::from_value(raw.clone()).map_err(|_| BAD)?;
            if !text.canonical_str(view.get()) || t != &shared(json!({"Var":{"Free":index}}), raw) {
                return Err(BAD.into());
            }
            regions.push(json!({"index":index,"name":null,"variance":"Covariant",
                "mutability":"Unknown","late_bound":true}));
            (Type::Str, shared(body(), raw))
        };
        if slots.get(i + 1).is_none_or(|s| s["ty"] != formal) {
            return Err(BAD.into());
        }
        params.push(ty);
    }
    if serde_json::to_value(&d.generics).ok() != Some(generics)
        || d.signature != nominals::signature(&inputs.iter().collect::<Vec<_>>(), &slots[0]["ty"])
    {
        return Err(BAD.into());
    }
    Ok(params)
}

pub(super) fn lower(source: &l::Source, d: &l::Declaration, text: &Intrinsics) -> Result<Function> {
    let mut b = d.body["Structured"].clone();
    let regions = b["bound_body_regions"].as_u64().ok_or(BAD)?;
    check_regions(&mut b, regions)?;
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let arity = id(&b["locals"]["arg_count"])?;
    if d.body.as_object().is_none_or(|v| v.len() != 1)
        || slots.len() > 256
        || arity == 0
        || arity >= slots.len()
    {
        return Err(BAD.into());
    }
    checked_string(source, text, &slots[0]["ty"])?;
    let parameters = parameters(text, d, slots)?;
    if parameters.len() != arity {
        return Err(BAD.into());
    }
    let targets = Targets::check(source, text, &slots[0]["ty"])?;
    // Rustc first freezes a tuple of parameter references. One Argument
    // temporary and one reborrow are created for each tuple position.
    let output = arity + 1;
    let arguments = output + 1;
    let tuple = arguments + 1;
    let n = slots.get(tuple).ok_or(BAD)?["ty"]["Untagged"]["Adt"]["generics"]["types"]
        .as_array()
        .ok_or(BAD)?
        .len();
    let displayed = tuple + 1 + n;
    let template_ref = displayed + 1 + 2 * n;
    let array_ref = template_ref + 2;
    let template = array_ref + 2;
    if n == 0
        || slots.len() != template + 1
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
                && s["mutable"]
                    == (!(1..=arity).contains(&i)
                        && ![tuple, displayed, template_ref + 1, array_ref + 1].contains(&i))
        })
    {
        return Err(BAD.into());
    }
    let steps = kinds(&b["body"])?;
    let mut cleanup: Vec<_> = (1..=arity)
        .rev()
        .chain([template])
        .map(|i| json!({"StorageDead":i}))
        .collect();
    cleanup.push(json!("UnwindResume"));
    let mut f = Frame {
        slots,
        steps: steps.iter(),
        cleanup,
        unit: targets.tuple(&[]),
    };
    for i in [0, output, arguments, tuple] {
        f.live(i)?;
    }
    f.ty(output, &slots[0]["ty"])?;
    f.ty(arguments, &nominal(targets.arguments, body()))?;
    let mut operands = Vec::new();
    let mut refs = Vec::new();
    let mut fields = Vec::new();
    for (i, slot) in slots.iter().enumerate().take(displayed).skip(tuple + 1) {
        f.live(i)?;
        let step = f.steps.as_slice().first().ok_or(BAD)?;
        let param = id(&step["Assign"][1]["Ref"]["place"]["kind"]["Local"])?;
        if !(1..=arity).contains(&param) {
            return Err(BAD.into());
        }
        f.loan(i, f.local(param))?;
        refs.push(slot["ty"].clone());
        fields.push(json!({"Move":f.local(i)}));
        operands.push(ValueId(param - 1));
    }
    f.aggregate(tuple, targets.tuple(&refs), fields)?;
    for i in (tuple + 1..displayed).rev() {
        f.dead(i)?
    }
    f.expect(json!({"Borrowck":{"FakeRead":f.local(tuple)}}))?;
    f.live(displayed)?;
    let argument = nominal(targets.argument, body());
    let mut items = Vec::new();
    for (k, reference) in refs.iter().enumerate() {
        let tmp = displayed + 1 + 2 * k;
        f.live(tmp)?;
        f.live(tmp + 1)?;
        let inner = &reference["Untagged"]["Ref"][1];
        let field = projection(f.local(tuple), json!({"Field":[null,k]}), reference);
        f.loan(tmp + 1, projection(field, json!("Deref"), inner))?;
        f.ty(tmp, &argument)?;
        f.call(
            tmp,
            targets.display,
            targets.display_args(source, inner)?,
            &[tmp + 1],
        )?;
        f.dead(tmp + 1)?;
        items.push(json!({"Move":f.local(tmp)}));
    }
    f.aggregate(displayed, array(&argument, count(n)), items)?;
    for k in (0..n).rev() {
        f.dead(displayed + 1 + 2 * k)?
    }
    f.expect(json!({"Borrowck":{"FakeRead":f.local(displayed)}}))?;
    for i in [template_ref, template_ref + 1, template] {
        f.live(i)?
    }
    let raw = f.steps.as_slice().first().ok_or(BAD)?["Assign"][1]["Aggregate"][1]
        .as_array()
        .ok_or(TEMPLATE)?;
    let mut bytes = Vec::new();
    for op in raw {
        let text = op["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .ok_or(TEMPLATE)?;
        let n = text.parse::<u8>().map_err(|_| TEMPLATE)?;
        if *op
            != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U8",n.to_string()]}},"ty":byte()}}})
        {
            return Err(TEMPLATE.into());
        }
        bytes.push(n);
    }
    let parts = decode(&bytes, &operands)?;
    f.aggregate(template, array(&byte(), count(bytes.len())), raw.clone())?;
    f.array_loan(template_ref, template)?;
    f.live(array_ref)?;
    f.live(array_ref + 1)?;
    f.array_loan(array_ref, displayed)?;
    let mut lengths = args(json!([body()]));
    lengths["const_generics"] = json!([count(bytes.len()), count(n)]);
    f.call(arguments, targets.new, lengths, &[template_ref, array_ref])?;
    for i in (template_ref..=array_ref + 1).rev() {
        f.dead(i)?
    }
    f.call(output, targets.format, args(json!([body()])), &[arguments])?;
    for i in [displayed, tuple, arguments] {
        f.dead(i)?
    }
    f.finish(output, &targets)?;
    let result = ValueId(arity);
    let block = Block {
        parameters: parameters
            .iter()
            .enumerate()
            .map(|(i, &ty)| (ValueId(i), ty))
            .collect(),
        instructions: vec![Instruction {
            result,
            operation: Operation::FormatDisplay(parts),
        }],
        terminator: Terminator::Return(result),
    };
    Ok(Function {
        parameters,
        result: Type::String,
        blocks: vec![block],
    })
}
