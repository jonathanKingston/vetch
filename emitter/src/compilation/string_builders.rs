//! A fresh, unaliased String returned after guarded content edits. A private
//! helper can update the string and a checked u32 counter in a local product.
//! References and partially moved products do not escape the source checker.
mod authority;
mod cleanup;
mod lower;
mod operations;

use super::Program;
use crate::{
    llbc as l, llbc_unit,
    scalar_core::{
        RecordContext, dispatch_prefix::nominals, promoted_str, readonly_host_leaf, wire_drop,
    },
};
use core_ir::{PointerWidth, Type};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
const BAD: &str = "expected one fresh String and scoped private edits";
const CALL: &str = "private string builder requires an exact standard operation";
const CLEANUP: &str = "private string builder release or unwind mismatch";

fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| BAD.into())
}
fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn free(id: usize) -> Value {
    json!({"Var":{"Free":id}})
}
fn loan(base: &Value, region: Value, mode: &str) -> Value {
    json!({"Untagged":{"Ref":[region,base,mode]}})
}
fn slot(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}
fn args(regions: Value) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}
fn binders(n: usize) -> Value {
    let mut result = nominals::binders(false);
    result["regions"] = json!((0..n).map(|index|json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})).collect::<Vec<_>>());
    result
}
fn kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .map(|s| s.get("kind").ok_or_else(|| BAD.into()))
        .collect()
}

#[derive(Clone, PartialEq)]
enum View {
    Input(usize),
    Literal(String),
}
#[derive(Clone, PartialEq)]
enum Condition {
    Input(usize),
    Above(u32),
}
enum Edit {
    Append(View),
    Clear,
    Add(u32),
    If(Condition, Vec<Edit>, Vec<Edit>),
}
#[derive(Clone, PartialEq)]
enum Binding {
    View(View),
    Test(Condition),
    Text,
    Product,
    Unit,
    Counter,
    Increment(u32),
    // A reservation must be consumed before any branch or unrelated call.
    TextLoan,
    ProductLoan(usize),
    HelperLoan,
    HelperReceiver,
}
#[derive(Clone, Default, PartialEq)]
struct State {
    live: BTreeSet<usize>,
    values: BTreeMap<usize, Binding>,
    // Conditional release slots remain after moving the content.
    owners: Vec<usize>,
    fresh: bool,
    initial: Option<u32>,
}

pub(super) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(inputs) = d.signature["inputs"].as_array() else {
        return false;
    };
    let text = |ty: &Value| {
        let reference = &ty["Untagged"]["Ref"];
        reference[2] == "Shared" && reference[1]["Untagged"]["Adt"]["builtin"] == "Str"
    };
    if !inputs.iter().any(text) || !inputs.iter().all(|ty| text(ty) || *ty == boolean()) {
        return false;
    }
    let Ok(steps) = kinds(&d.body["Structured"]["body"]) else {
        return false;
    };
    if steps.iter().any(|s| s.get("Loop").is_some())
        || super::string_arguments::char_iter::candidate(source, d)
    {
        return false;
    }
    steps.iter().any(|s| {
        let target = &s["Call"]["call"]["func"]["Regular"]["kind"]["Fun"];
        index(target)
            .ok()
            .and_then(|id| source.translated.fun_decls.get(id))
            .and_then(Option::as_ref)
            .is_some_and(|method| {
                method.item_meta.diagnostic_item == "string_new"
                    && method.signature["output"] == d.signature["output"]
            })
    })
}

pub(super) fn selected(source: &l::Source, roots: &[String]) -> bool {
    source.translated.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| roots.iter().any(|r| r == name))
            && candidate(source, d)
    })
}

struct Context<'a> {
    source: &'a l::Source,
    records: RecordContext<'a>,
    releases: wire_drop::Releases,
    string: &'a Value,
    view: &'a Value,
    glue: usize,
}

pub(super) fn lower(
    source: &l::Source,
    profile: PointerWidth,
    roots: &[String],
) -> Result<Program> {
    let mut functions = Vec::new();
    let first = super::string_arguments::selected_root(source, roots.first().ok_or(BAD)?)?;
    let mut records = llbc_unit::source_records(source, profile, &[], false)?;
    let string = &first.signature["output"];
    super::string_arguments::checked_string(source, &records.owned_text, string)?;
    let view = first.signature["inputs"]
        .as_array()
        .ok_or(BAD)?
        .iter()
        .find_map(|ty| ty.pointer("/Untagged/Ref/1"))
        .ok_or(BAD)?;
    let id = index(&view["Untagged"]["Adt"]["id"])?;
    if *view != json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([])),"builtin":"Str"}}}) {
        return Err(BAD.into());
    }
    records.owned_text.standalone_text(source, id)?;
    let glue = records.owned_text.standard_destructor(source)?;
    let releases = wire_drop::Releases::identify(source, &records);
    let context = Context {
        source,
        records,
        releases,
        string,
        view,
        glue,
    };
    for name in roots {
        let d = super::string_arguments::selected_root(source, name)?;
        if !candidate(source, d) {
            return Err(BAD.into());
        }
        let frame = Frame::new(&context, d, None)?;
        let mut state = State::default();
        let mut parameters = vec![];
        let mut inputs = vec![];
        let mut views = 0;
        for i in 1..=frame.args {
            let (ty, value) = if frame.ty(i)? == &boolean() {
                inputs.push(boolean());
                (Type::Bool, Binding::Test(Condition::Input(i - 1)))
            } else {
                frame.reference(i, view, "Shared")?;
                inputs.push(loan(view, free(views), "Shared"));
                views += 1;
                (Type::Str, Binding::View(View::Input(i - 1)))
            };
            state.live.insert(i);
            state.values.insert(i, value);
            parameters.push(ty);
        }
        if json!(d.generics) != binders(views)
            || d.signature != nominals::signature(&inputs.iter().collect::<Vec<_>>(), string)
            || frame.ty(0)? != string
        {
            return Err(BAD.into());
        }
        let mut edits = vec![];
        frame.run(&mut state, &mut edits)?;
        functions.push(lower::function(
            parameters,
            state.initial.unwrap_or(0),
            &edits,
        ));
    }
    Ok(Program {
        functions,
        records: vec![],
        enums: vec![],
    })
}

struct Frame<'a, 's> {
    context: &'a Context<'s>,
    block: &'a Value,
    rows: &'a [Value],
    args: usize,
    bound: usize,
    // Present only in a private helper taking &mut (String, u32) and &str.
    product: Option<&'a Value>,
}

impl<'a, 's> Frame<'a, 's> {
    fn new(
        context: &'a Context<'s>,
        d: &'a l::Declaration,
        product: Option<&'a Value>,
    ) -> Result<Self> {
        let body = &d.body["Structured"];
        let rows = body["locals"]["locals"].as_array().ok_or(BAD)?;
        let args = index(&body["locals"]["arg_count"])?;
        if !nominals::closed_local(d)
            || d.src != "Normal"
            || args >= rows.len()
            || rows.iter().enumerate().any(|(i, row)| {
                row["index"] != i
                    || !row["mutable"].is_boolean()
                    || row["borrowck_constraints"] != json!([])
                    || row.get("drop_flag_for") != Some(&Value::Null)
            })
        {
            return Err(BAD.into());
        }
        Ok(Self {
            context,
            block: &body["body"],
            rows,
            args,
            bound: index(&body["bound_body_regions"])?,
            product,
        })
    }
    fn ty(&self, i: usize) -> Result<&Value> {
        self.rows
            .get(i)
            .and_then(|r| r.get("ty"))
            .ok_or_else(|| BAD.into())
    }
    fn local(&self, p: &Value) -> Result<usize> {
        let id = index(&p["kind"]["Local"])?;
        if *p != slot(id, self.ty(id)?) {
            return Err(BAD.into());
        }
        Ok(id)
    }
    fn region(&self, r: &Value) -> Result<()> {
        let id = index(&r["Body"])?;
        if id >= self.bound || *r != json!({"Body":id}) {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn reference(&self, id: usize, ty: &Value, mode: &str) -> Result<()> {
        let actual = self.ty(id)?;
        let r = &actual["Untagged"]["Ref"][0];
        self.region(r)?;
        if *actual != loan(ty, r.clone(), mode) {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn run(&self, state: &mut State, edits: &mut Vec<Edit>) -> Result<()> {
        let steps = kinds(self.block)?;
        let [prefix @ .., ret] = steps.as_slice() else {
            return Err(BAD.into());
        };
        self.sequence(prefix, state, edits)?;
        let expected = if self.product.is_some() {
            Binding::Unit
        } else {
            Binding::Text
        };
        if **ret != "Return"
            || !state.owners.is_empty()
            || state.live != BTreeSet::from([0])
            || state.values != BTreeMap::from([(0, expected)])
            || self.product.is_none() && !state.fresh
        {
            return Err(BAD.into());
        }
        Ok(())
    }
}
