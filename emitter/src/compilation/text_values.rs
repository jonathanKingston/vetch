//! Closed scalar/text conversions and immutable string expressions. Erase
//! a private parse result only for an immediate unwrap_or with a previously
//! evaluated scalar. Check moves and loans before keeping content snapshots.
use super::{
    Program,
    string_arguments::{checked_string, selected_root},
};
use crate::{
    llbc as l,
    scalar_core::{
        dispatch_prefix::nominals, owned_text::Intrinsics, readonly_host_leaf, sum_methods,
    },
};
use core_ir::{Block, Function, Instruction, Operation, Terminator, Type, UInt, ValueId};
use serde_json::{Value, json};

mod linear;
mod methods;
type Result<T> = std::result::Result<T, String>;
const BAD: &str = "expected a closed i32 or u32 decimal conversion";
const PARSE: &str = "expected str::parse::<i32/u32>().unwrap_or(integer)";
const FORMAT: &str = "expected standard i32 or u32 ToString";

fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|id| usize::try_from(id).ok())
        .ok_or_else(|| BAD.into())
}

/// A routing hint only. An unrelated declaration cannot select this path.
pub(super) fn selected(source: &l::Source, roots: &[String]) -> bool {
    selects(source, roots, candidate)
}

fn selects(
    source: &l::Source,
    roots: &[String],
    matches: fn(&l::Source, &l::Declaration) -> bool,
) -> bool {
    source.translated.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| roots.iter().any(|r| r == name))
            && matches(source, d)
    })
}

pub(super) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    for step in steps {
        let Some(call) = step["kind"].get("Call") else {
            continue;
        };
        let function = &call["call"]["func"]["Regular"];
        let target = &function["kind"]["Fun"];
        let Some(Some(f)) = id(target)
            .ok()
            .and_then(|n| source.translated.fun_decls.get(n))
        else {
            continue;
        };
        let [a, b, _, c] = f.item_meta.name.as_slice() else {
            continue;
        };
        if f.item_meta.is_local {
            continue;
        }
        match (a.ident(), b.ident(), c.ident()) {
            (Some("core"), Some("str"), Some("parse")) => return true,
            // String/str ToString shares the same blanket declaration.
            // Those receivers must keep their own loan and release checks.
            (Some("alloc"), Some("string"), Some("to_string"))
                if function["generics"]["types"][0]["Untagged"]
                    .get("Scalar")
                    .is_some() =>
            {
                return true;
            }
            _ => {}
        }
    }
    linear::candidate(source, d) || linear::closures::candidate(source, d)
}

/// Owned FnOnce arguments must be validated before generic scalar closure
/// specialization. Parse raw closure metadata only in units that need it.
pub(super) fn with_closures(
    source: &l::Source,
    input: &[u8],
    roots: &[String],
) -> Result<Option<Program>> {
    if !selects(source, roots, linear::closures::candidate) {
        return Ok(None);
    }
    let raw: l::wire::File =
        serde_json::from_slice(input).map_err(|_| "malformed text closure unit")?;
    lower_with(source, roots, Some(&raw.translated)).map(Some)
}

pub(super) fn lower(source: &l::Source, roots: &[String]) -> Result<Program> {
    lower_with(source, roots, None)
}

fn lower_with(source: &l::Source, roots: &[String], raw: Option<&Value>) -> Result<Program> {
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
    {
        return Err("text values require an unhosted module".into());
    }
    let mut text = Intrinsics::identify(source)?;
    let mut functions = Vec::new();
    for root in roots {
        let d = selected_root(source, root)?;
        let body = &d.body["Structured"];
        let frame = Frame {
            locals: body["locals"]["locals"].as_array().ok_or(BAD)?,
            steps: body["body"]["statements"].as_array().ok_or(BAD)?,
            arity: id(&body["locals"]["arg_count"])?,
        };
        if linear::closures::candidate(source, d) {
            functions.push(linear::closures::lower(
                source,
                d,
                &mut text,
                frame,
                raw.ok_or("missing text closure metadata")?,
            )?);
            continue;
        }
        if linear::candidate(source, d) {
            functions.push(linear::lower(source, d, &mut text, frame)?);
            continue;
        }
        if d.body.as_object().is_none_or(|m| m.len() != 1)
            || !frame.locals.iter().enumerate().all(|(i, slot)| {
                slot["index"] == i
                    && slot["borrowck_constraints"] == json!([])
                    && slot["drop_flag_for"] == Value::Null
                    && slot["mutable"] == (i == 0 || i > frame.arity)
            })
        {
            return Err(BAD.into());
        }
        functions.push(match (frame.arity, frame.locals.len(), frame.steps.len()) {
            (1, 3, 7) if body["bound_body_regions"] == 6 => frame.format(source, d, &text)?,
            (2, 6, 14) => frame.parse(source, d, &mut text)?,
            _ => return Err(BAD.into()),
        });
    }
    Ok(Program {
        functions,
        records: vec![],
        enums: vec![],
    })
}

fn integer(t: &Value) -> Result<Type> {
    if t == &json!({"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}) {
        Ok(Type::I32)
    } else if t == &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) {
        Ok(Type::UInt(UInt::U32))
    } else {
        Err(BAD.into())
    }
}
fn args(types: &[&Value]) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn adt(id: usize, builtin: Option<&str>, types: &[&Value]) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(types),"builtin":builtin}}})
}
fn shared(region: Value, t: &Value) -> Value {
    json!({"Untagged":{"Ref":[region,t,"Shared"]}})
}
fn leaf(parameters: Vec<Type>, result: Type, operation: Operation) -> Function {
    let output = ValueId(parameters.len());
    let inputs = parameters
        .iter()
        .copied()
        .enumerate()
        .map(|(i, t)| (ValueId(i), t))
        .collect();
    Function {
        parameters,
        result,
        blocks: vec![Block {
            parameters: inputs,
            instructions: vec![Instruction {
                result: output,
                operation,
            }],
            terminator: Terminator::Return(output),
        }],
    }
}

#[derive(Clone, Copy)]
struct Frame<'a> {
    locals: &'a [Value],
    steps: &'a [Value],
    arity: usize,
}

impl Frame<'_> {
    // The exact frame size is checked before indexing these fixed slots.
    fn ty(&self, i: usize) -> &Value {
        &self.locals[i]["ty"]
    }
    fn place(&self, i: usize) -> Value {
        json!({"kind":{"Local":i},"ty":self.ty(i)})
    }
    fn step(&self, i: usize) -> &Value {
        &self.steps[i]["kind"]
    }
    fn live(&self, step: usize, local: usize) -> bool {
        self.step(step) == &json!({"StorageLive":local})
    }
    fn dead(&self, step: usize, local: usize) -> bool {
        self.step(step) == &json!({"StorageDead":local})
    }
    fn assign(&self, step: usize, local: usize, rhs: Value) -> bool {
        self.step(step) == &json!({"Assign":[self.place(local),rhs]})
    }
    fn call(&self, step: usize, dest: usize, arguments: &[usize]) -> Result<(usize, &Value)> {
        let target = &self.step(step)["Call"]["call"]["func"]["Regular"];
        let id = id(&target["kind"]["Fun"])?;
        let generics = &target["generics"];
        let operands = arguments
            .iter()
            .map(|i| json!({"Move":self.place(*i)}))
            .collect::<Vec<_>>();
        let unwind = &self.step(step)["Call"]["on_unwind"];
        let cleanup = unwind["statements"].as_array().ok_or(BAD)?;
        if cleanup.len() != self.arity + 1
            || cleanup[self.arity]["kind"] != "UnwindResume"
            || !(0..self.arity).all(|i| cleanup[i]["kind"] == json!({"StorageDead":self.arity-i}))
            || self.step(step)
                != &json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":generics}},
                    "args":operands,"safety":"Inherit"},"dest":self.place(dest),"on_unwind":unwind}})
        {
            return Err(BAD.into());
        }
        Ok((id, generics))
    }

    fn format(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        text: &Intrinsics,
    ) -> Result<Function> {
        let word = self.ty(1);
        let ty = integer(word)?;
        checked_string(source, text, self.ty(0))?;
        let metadata = &self.step(2)["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        nominals::unit(source, metadata)?;
        let borrow = json!({"Ref":{"place":self.place(1),"kind":"Shared",
            "ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":metadata}}}}});
        if d.signature != nominals::signature(&[word], self.ty(0))
            || json!(d.generics) != nominals::binders(false)
            || self.ty(2) != &shared(json!({"Body":1}), word)
            || !self.live(0, 0)
            || !self.live(1, 2)
            || !self.assign(2, 2, borrow)
            || !self.dead(4, 2)
            || !self.dead(5, 1)
            || self.step(6) != "Return"
        {
            return Err(FORMAT.into());
        }
        let (method, generics) = self.call(3, 0, &[2])?;
        methods::format(source, method, generics, word, self.ty(0), 5)?;
        Ok(leaf(
            vec![ty],
            Type::String,
            Operation::IntegerToString(ValueId(0)),
        ))
    }

    fn parse(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        text: &mut Intrinsics,
    ) -> Result<Function> {
        // An explicit turbofish adds one body region. In both canonical
        // layouts the reborrow and call refer to the same relative slots.
        let base = match d.body["Structured"]["bound_body_regions"].as_u64() {
            Some(7) => 1,
            Some(8) => 2,
            _ => return Err(PARSE.into()),
        };
        let word = self.ty(2);
        let ty = integer(word)?;
        let str_id = id(&self.ty(1)["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"])?;
        text.standalone_text(source, str_id)?;
        let view = adt(str_id, Some("Str"), &[]);
        let result = l::result_schema::identify(source)?.ok_or(PARSE)?.def_id;
        let error = methods::parse_error(source)?;
        let copy = if ty == Type::I32 {
            readonly_host_leaf::copy_i32(source)?
        } else {
            readonly_host_leaf::copy_u32(source)?
        };
        let borrow = json!({"Ref":{"kind":"Shared","place":{"kind":{"Projection":[self.place(1),"Deref"]},"ty":view},
            "ptr_metadata":{"Read":{"kind":{"Projection":[self.place(1),"PtrMetadata"]},
                "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}}}}});
        let fallback = json!({"Use":[{"Copy":[self.place(2),copy]},"Yes"]});
        if d.signature
            != nominals::signature(&[&shared(json!({"Var":{"Free":0}}), &view), word], word)
            || json!(d.generics) != nominals::binders(true)
            || self.ty(0) != word
            || self.ty(1) != &shared(json!({"Body":base}), &view)
            || self.ty(3) != &adt(result, None, &[word, &error])
            || self.ty(4) != &shared(json!({"Body":base+1}), &view)
            || self.ty(5) != word
            || !self.live(0, 0)
            || !self.live(1, 3)
            || !self.live(2, 4)
            || !self.assign(3, 4, borrow)
            || !self.dead(5, 4)
            || !self.live(6, 5)
            || !self.assign(7, 5, fallback)
            || !self.dead(9, 5)
            || !self.dead(10, 3)
            || !self.dead(11, 2)
            || !self.dead(12, 1)
            || self.step(13) != "Return"
        {
            return Err(PARSE.into());
        }
        let (method, generics) = self.call(4, 3, &[4])?;
        methods::parse(
            source,
            (method, generics, base + 5),
            word,
            &view,
            result,
            &error,
        )?;
        let (method, _) = self.call(8, 0, &[3, 5])?;
        nominals::function(source, method)?;
        let call: l::CallStatement =
            serde_json::from_value(self.step(8)["Call"].clone()).map_err(|_| PARSE)?;
        if !sum_methods::result_or(&source.translated, &call) {
            return Err(PARSE.into());
        }
        Ok(leaf(
            vec![Type::Str, ty],
            ty,
            Operation::ParseIntegerOr {
                text: ValueId(0),
                fallback: ValueId(1),
            },
        ))
    }
}
