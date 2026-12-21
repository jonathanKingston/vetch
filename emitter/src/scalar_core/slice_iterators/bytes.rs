//! Checked byte-slice iterator consumers with an optional scalar capture.
//! Resolve the actual Iterator and FnMut dispatch, then check both the caller
//! and the closure before compiling the body to an ordinary typed loop.
//! The Iter is fresh and private. Shared input aliases cannot escape the
//! function. The only accepted callbacks are one comparison or standard
//! ASCII class for any/all, a checked comparison increment for fold, or
//! one optionally shifted byte comparison for filter followed by count.
mod authority;
mod body;
mod environment;
mod filter;
mod lower;

use super::*;
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf};
use core_ir::{Boundary, Comparison, UInt};
use evidence::{bindings, free, generics, impl_parameters, lifetime};
use ranges::evidence::{
    checked_trait, foreign, function, implementation, indexed, reference, variable, witness,
};

const BAD: &str = "expected a closed immutable byte slice consumer";
const METHOD: &str = "byte iterator requires standard dispatch";
const CLOSURE: &str = "byte iterator needs the matching local FnMut implementation";
const BODY: &str = "byte fold requires a checked scalar predicate addition";

fn byte() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U8"}}}})
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn shared(r: &Value, t: &Value) -> Value {
    borrow(r, t, "Shared")
}
fn tuple(id: usize, fields: &[&Value]) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":arguments(fields,&[]),"builtin":"Tuple"}}})
}
fn lifetimes(regions: &[Value]) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}
fn bound(depth: usize, n: usize) -> Value {
    json!({"Var":{"Bound":[depth,n]}})
}
fn variable_at(depth: usize, n: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Bound":[depth,n]}}})
}
fn closure(id: usize, regions: &[Value]) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":lifetimes(regions),"builtin":null}}})
}
fn names(d: &l::Declaration) -> Option<Vec<Value>> {
    d.item_meta
        .name
        .iter()
        .map(|part| match part {
            l::PathPart::Ident {
                ident: (name, zero),
            } if *zero == 0 => Some(json!({"Ident":[name,0]})),
            _ => None,
        })
        .collect()
}
#[derive(Clone, Copy, Eq, PartialEq)]
enum Capture {
    None,
    Byte,
    Word,
    Char,
}
impl Capture {
    fn ty(self) -> Option<Value> {
        match self {
            Self::None => None,
            Self::Byte => Some(byte()),
            Self::Word => Some(word()),
            Self::Char => Some(json!({"Untagged":{"Scalar":"Char"}})),
        }
    }
}
struct FilterPredicate {
    op: Comparison,
    shift: Option<(core_ir::WordOp, u8)>,
    limit: u8,
}

enum Predicate {
    Capture(Comparison),
    Literal(Comparison, u8),
    Interval(u8, u8),
}
#[derive(Clone, Copy, Eq, PartialEq)]
enum Consumer {
    Fold(UInt),
    FilterCount,
    Any,
    All,
}
impl Consumer {
    fn name(self) -> &'static str {
        match self {
            Self::Fold(_) => "fold",
            Self::FilterCount => "filter",
            Self::Any => "any",
            Self::All => "all",
        }
    }
    fn path(self) -> &'static str {
        match self {
            Self::Fold(_) => "core::slice::iter::impl::fold",
            Self::FilterCount => "core::iter::traits::iterator::Iterator::filter",
            Self::Any => "core::slice::iter::impl::any",
            Self::All => "core::slice::iter::impl::all",
        }
    }
    fn result(self) -> Value {
        match self {
            Self::Fold(UInt::U32) => word(),
            Self::Fold(_) => usize_type(),
            _ => boolean(),
        }
    }
}
struct Plan<'a> {
    source: &'a l::Source,
    consumer: Consumer,
    capture: Capture,
    text: Option<usize>,
    iter: usize,
    tuple: usize,
    env: usize,
    callable: usize,
    implementation: usize,
}
impl Plan<'_> {
    fn region_count(&self) -> usize {
        2 + usize::from(self.capture != Capture::None)
    }
    fn inputs(&self, r: &Value) -> Vec<Value> {
        let item = shared(r, &byte());
        if matches!(self.consumer, Consumer::Fold(_)) {
            vec![self.consumer.result(), item]
        } else {
            vec![item]
        }
    }
    fn bundle(&self, r: &Value) -> Value {
        tuple(self.tuple, &self.inputs(r).iter().collect::<Vec<_>>())
    }
    fn method(&self, trait_id: usize, regions: &[Value]) -> Value {
        reference(
            trait_id,
            &[
                &closure(self.env, regions),
                &self.bundle(&regions[1]),
                &self.consumer.result(),
            ],
        )
    }
    fn input_type(&self) -> Value {
        match self.text {
            Some(n) => {
                json!({"Untagged":{"Adt":{"id":n,"generics":arguments(&[],&[]),"builtin":"Str"}}})
            }
            None => slice(&byte()),
        }
    }
    fn check_signature(&self, d: &l::Declaration) -> Result<()> {
        let mut inputs = vec![shared(&free(0), &self.input_type())];
        if let Some(arg) = self.capture.ty() {
            inputs.push(arg);
        }
        let result = if matches!(self.consumer, Consumer::Fold(_) | Consumer::FilterCount) {
            usize_type()
        } else {
            boolean()
        };
        if d.signature != signature(&inputs.iter().collect::<Vec<_>>(), &result) {
            return Err(BAD.into());
        }
        Ok(())
    }
}

pub(crate) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    let first = &d.signature["inputs"][0]["Untagged"]["Ref"][1];
    let bytes = *first == slice(&byte());
    (bytes || first["Untagged"]["Adt"]["builtin"] == "Str")
        && steps.iter().any(|s| {
            id(&s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])
                .and_then(|n| source.translated.fun_decls.get(n))
                .and_then(Option::as_ref)
                .is_some_and(|d| {
                    if bytes
                        && d.item_meta
                            .name
                            .iter()
                            .map(l::PathPart::ident)
                            .eq(Consumer::FilterCount.path().split("::").map(Some))
                    {
                        return true;
                    }
                    let [krate, slice, iter, _, method] = d.item_meta.name.as_slice() else {
                        return false;
                    };
                    krate.ident() == Some("core")
                        && slice.ident() == Some("slice")
                        && iter.ident() == Some("iter")
                        && matches!(method.ident(), Some("fold" | "any" | "all"))
                })
        })
}
pub(crate) fn lower(
    source: &l::Source,
    roots: &[String],
) -> Result<Option<(Vec<core_ir::Function>, Boundary)>> {
    let t = &source.translated;
    if !t.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| roots.iter().any(|r| r == n))
            && candidate(source, d)
    }) {
        return Ok(None);
    }
    let iter = evidence::iterator_type(t).ok_or(METHOD)?;
    let mut functions = Vec::new();
    let mut boundary = Boundary::CheckedRustScalars;
    for root in roots {
        let mut matches = t.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.src == "Normal"
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root)
        });
        let d = matches.next().ok_or(BAD)?;
        let path = names(d).ok_or(BAD)?;
        let mut params = empty();
        params["regions"] = json!([lifetime(0, "Covariant", true)]);
        if matches.next().is_some()
            || !nominals::closed_local(d)
            || !d.item_meta.attr_info.public
            || t.fun_decls
                .get(d.def_id)
                .and_then(Option::as_ref)
                .is_none_or(|e| !std::ptr::eq(d, e))
            || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
            || path.len() < 2
            || path[0] != json!({"Ident":[t.crate_name,0]})
            || json!(d.generics) != params
        {
            return Err(BAD.into());
        }
        indexed(t, json!({"Fun":d.def_id}), &json!(path)).ok_or(BAD)?;
        let sites = d.body["Structured"]["body"]["statements"]
            .as_array()
            .ok_or(BAD)?
            .iter()
            .filter_map(|s| s["kind"].get("Call"))
            .map(|site| &site["call"]["func"]["Regular"])
            .collect::<Vec<_>>();
        if let [start, filter, count] = sites.as_slice()
            && d.signature["output"] == usize_type()
        {
            functions.push(filter::lower(
                source,
                d,
                &path,
                iter,
                [start, filter, count],
            )?);
            continue;
        }
        let [prefix @ .., start, call] = sites.as_slice() else {
            return Err(BAD.into());
        };
        let method = nominals::function(source, id(&call["kind"]["Fun"]).ok_or(BAD)?)?;
        let args = &call["generics"];
        let ty = &args["types"][1];
        let consumer = match method.item_meta.name.last().and_then(l::PathPart::ident) {
            Some("fold") if *ty == word() => Consumer::Fold(UInt::U32),
            Some("fold") if *ty == usize_type() => Consumer::Fold(UInt::Usize),
            Some("any") => Consumer::Any,
            Some("all") => Consumer::All,
            _ => return Err(METHOD.into()),
        };
        let capture = match d.signature["inputs"].as_array().ok_or(BAD)?.as_slice() {
            [_] => Capture::None,
            [_, t] if *t == byte() => Capture::Byte,
            [_, t] if *t == word() => Capture::Word,
            [_, t] if t["Untagged"]["Scalar"] == "Char" => Capture::Char,
            _ => return Err(BAD.into()),
        };
        let text = match prefix {
            [] => None,
            [as_bytes] => Some(body::as_bytes(source, as_bytes)?),
            _ => return Err(BAD.into()),
        };
        let proof = &args["trait_refs"][0]["skip_binder"]["Untagged"];
        let plan = Plan {
            source,
            consumer,
            capture,
            text,
            iter,
            tuple: id(&proof["trait_decl_ref"]["generics"]["types"][1]["Untagged"]["Adt"]["id"])
                .ok_or(BAD)?,
            env:
                id(
                    &args["types"].as_array().and_then(|a| a.last()).ok_or(BAD)?["Untagged"]["Adt"]
                        ["id"],
                )
                .ok_or(BAD)?,
            callable: id(&proof["trait_decl_ref"]["id"]).ok_or(BAD)?,
            implementation: id(&proof["kind"]["TraitImpl"]["id"]).ok_or(BAD)?,
        };
        plan.check_signature(d)?;
        nominals::unit(source, &tuple(plan.tuple, &[]))?;
        plan.dispatch(call).ok_or(METHOD)?;
        let body = plan.closure_body(&path).ok_or(CLOSURE)?;
        let function = match consumer {
            Consumer::Fold(width) if text.is_none() && capture == Capture::Byte => {
                let initial = plan.fold_root(d, start, call)?;
                let op = plan.fold_predicate(body)?;
                lower::function(width, initial, op)
            }
            Consumer::Fold(_) | Consumer::FilterCount => return Err(BAD.into()),
            Consumer::Any | Consumer::All => {
                plan.short_root(d, prefix.first().copied(), start, call)?;
                let predicate = plan.short_predicate(body)?;
                if text.is_some() || capture == Capture::Char {
                    boundary = Boundary::CheckedRustText;
                }
                lower::short_circuit(&plan, predicate)?
            }
        };
        functions.push(function);
    }
    Ok(Some((functions, boundary)))
}
