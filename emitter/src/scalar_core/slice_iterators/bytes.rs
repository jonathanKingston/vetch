//! Checked byte-slice iterator consumers with immutable scalar captures.
//! Resolve the actual Iterator and FnMut dispatch, then check both the caller
//! and the closure before compiling the body to an ordinary typed loop.
//! The Iter is fresh and private. Shared input aliases cannot escape the
//! function. The only accepted callbacks are one comparison or standard
//! ASCII class for any/all (optionally after copied), a literal, captured
//! byte, two-needle or outside-interval test for position/rposition over
//! slices or UTF-8 views, a checked comparison increment for fold, or
//! one optionally shifted byte comparison for filter followed by count,
//! or a byte copy and optional widening for map followed by checked sum.
mod authority;
mod body;
mod copied;
mod defaults;
mod environment;
mod filter;
mod lower;
mod mapped;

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
fn adapted(n: usize, base: &Value, closure: &Value) -> Value {
    json!({"Untagged":{"Adt":{"id":n,"generics":arguments(&[base,closure],&[]),"builtin":null}}})
}

fn type_param(index: usize, name: &str, variance: &str) -> Value {
    json!({"index":index,"name":name,"variance":variance})
}
fn nominal_adapter(t: &l::Translated, n: usize, name: &str, names: &[&str]) -> Option<()> {
    let d = t.type_decls.get(n)?.as_ref()?;
    let path = foreign(&d.item_meta, name, None, None)?;
    indexed(t, json!({"Type":n}), &path)?;
    let mut params = empty();
    params["types"] = Value::Array(
        names
            .iter()
            .enumerate()
            .map(|(i, name)| type_param(i, name, "Covariant"))
            .collect(),
    );
    (d.def_id == n
        && d.kind == "Opaque"
        && d.ptr_metadata == "None"
        && d.src == "Normal"
        && t.type_decls
            .iter()
            .flatten()
            .filter(|row| row.def_id == n)
            .count()
            == 1
        && json!(d.generics) == params)
        .then_some(())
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
    BytePair,
    Word,
    Char,
}
impl Capture {
    fn count(self) -> usize {
        match self {
            Self::None => 0,
            Self::BytePair => 2,
            Self::Byte | Self::Word | Self::Char => 1,
        }
    }

    fn ty(self) -> Option<Value> {
        match self {
            Self::None => None,
            Self::Byte | Self::BytePair => Some(byte()),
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
    Outside(u8, u8),
    EitherByte,
}
#[derive(Clone, Copy, Eq, PartialEq)]
enum Consumer {
    Fold(UInt),
    FilterCount,
    MapSum(UInt),
    MapCollect(UInt, usize),
    Any,
    All,
    Position {
        option: usize,
        needle_first: bool,
        reverse: bool,
    },
}
impl Consumer {
    fn name(self) -> &'static str {
        match self {
            Self::Fold(_) => "fold",
            Self::FilterCount => "filter",
            Self::MapSum(_) | Self::MapCollect(..) => "map",
            Self::Any => "any",
            Self::All => "all",
            Self::Position { reverse: true, .. } => "rposition",
            Self::Position { .. } => "position",
        }
    }
    fn path(self) -> &'static str {
        match self {
            Self::Fold(_) => "core::slice::iter::impl::fold",
            Self::FilterCount => "core::iter::traits::iterator::Iterator::filter",
            Self::MapSum(_) | Self::MapCollect(..) => mapped::MAP,
            Self::Any => "core::slice::iter::impl::any",
            Self::All => "core::slice::iter::impl::all",
            Self::Position { reverse: true, .. } => "core::slice::iter::impl::rposition",
            Self::Position { .. } => "core::slice::iter::impl::position",
        }
    }
    fn needle_first(self) -> bool {
        matches!(
            self,
            Self::Position {
                needle_first: true,
                ..
            }
        )
    }
    fn reverse(self) -> bool {
        matches!(self, Self::Position { reverse: true, .. })
    }
    fn callback(self, args: &Value) -> Option<&Value> {
        let types = args["types"].as_array()?;
        if self.reverse() {
            types.get(1)
        } else {
            types.last()
        }
    }
    // Both searches return an index while their callbacks return bool.
    fn short_output(self) -> Value {
        match self {
            Self::Position { option, .. } => nominal(option, &usize_type()),
            _ => boolean(),
        }
    }
    fn result(self) -> Value {
        match self {
            Self::MapSum(UInt::U8) | Self::MapCollect(UInt::U8, _) => byte(),
            Self::Fold(UInt::U32) | Self::MapSum(UInt::U32) | Self::MapCollect(UInt::U32, _) => {
                word()
            }
            Self::Fold(_) | Self::MapSum(_) | Self::MapCollect(..) => usize_type(),
            _ => boolean(),
        }
    }
}
struct Plan<'a> {
    source: &'a l::Source,
    consumer: Consumer,
    capture: Capture,
    text: Option<usize>,
    copied: Option<usize>,
    iter: usize,
    tuple: usize,
    env: usize,
    callable: usize,
    implementation: usize,
}
impl Plan<'_> {
    fn region_count(&self) -> usize {
        // Only iterating by reference binds an item lifetime.
        1 + usize::from(self.copied.is_none()) + self.capture.count()
    }
    fn inputs(&self, r: &Value) -> Vec<Value> {
        if self.copied.is_some() {
            return vec![byte()];
        }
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
        let args = if self.copied.is_some() {
            tuple(self.tuple, &[&byte()])
        } else {
            self.bundle(&regions[1])
        };
        reference(
            trait_id,
            &[&closure(self.env, regions), &args, &self.consumer.result()],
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
    fn parameters(&self, region: &Value) -> Vec<Value> {
        let mut inputs = vec![shared(region, &self.input_type())];
        if let Some(arg) = self.capture.ty() {
            inputs.extend(std::iter::repeat_n(arg, self.capture.count()));
            if self.consumer.needle_first() {
                inputs.rotate_left(1);
            }
        }
        inputs
    }
    fn check_signature(&self, d: &l::Declaration) -> Result<()> {
        let inputs = self.parameters(&free(0));
        let result = match self.consumer {
            Consumer::Fold(_) | Consumer::FilterCount => usize_type(),
            Consumer::MapSum(_) => self.consumer.result(),
            Consumer::MapCollect(_, vector) => nominal(vector, &self.consumer.result()),
            _ => self.consumer.short_output(),
        };
        if d.signature != signature(&inputs.iter().collect::<Vec<_>>(), &result) {
            return Err(BAD.into());
        }
        Ok(())
    }
}

/// Route a single byte search through the same checked collection frontend
/// as a mixed module. A hint never admits a call, body or Option input.
pub fn position_candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let output = &d.signature["output"];
    let Some(n) = id(&output["Untagged"]["Adt"]["id"]) else {
        return false;
    };
    *output == nominal(n, &usize_type())
        && candidate(source, d)
        && authority::position_option(source) == Some(n)
}

pub(crate) fn candidate(source: &l::Source, d: &l::Declaration) -> bool {
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    let first = &d.signature["inputs"][0]["Untagged"]["Ref"][1];
    let bytes = *first == slice(&byte());
    let inputs = &d.signature["inputs"];
    let third = &inputs[2]["Untagged"]["Ref"][1];
    let needle_first = inputs[0] == byte()
        && (inputs[1]["Untagged"]["Ref"][1] == slice(&byte())
            || inputs[1] == byte()
                && (*third == slice(&byte()) || third["Untagged"]["Adt"]["builtin"] == "Str"));
    (bytes || needle_first || first["Untagged"]["Adt"]["builtin"] == "Str")
        && steps.iter().any(|s| {
            id(&s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])
                .and_then(|n| source.translated.fun_decls.get(n))
                .and_then(Option::as_ref)
                .is_some_and(|d| {
                    if copied::terminal(d)
                        || bytes
                            && [Consumer::FilterCount.path(), mapped::SUM, mapped::COLLECT]
                                .iter()
                                .any(|path| {
                                    d.item_meta
                                        .name
                                        .iter()
                                        .map(l::PathPart::ident)
                                        .eq(path.split("::").map(Some))
                                })
                    {
                        return true;
                    }
                    let [krate, slice, iter, _, method] = d.item_meta.name.as_slice() else {
                        return false;
                    };
                    krate.ident() == Some("core")
                        && slice.ident() == Some("slice")
                        && iter.ident() == Some("iter")
                        && (matches!(method.ident(), Some("position" | "rposition"))
                            || !needle_first
                                && matches!(method.ident(), Some("fold" | "any" | "all")))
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
        if let [start, map, end] = sites.as_slice()
            && let Some(n) = id(&map["kind"]["Fun"])
            && nominals::function(source, n)?
                .item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                == Some("map")
        {
            functions.push(mapped::lower(source, d, &path, iter, [start, map, end])?);
            continue;
        }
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
            Some(name @ ("position" | "rposition")) => Consumer::Position {
                option: authority::position_option(source).ok_or(METHOD)?,
                needle_first: d.signature["inputs"][0] == byte(),
                reverse: name == "rposition",
            },
            _ => return Err(METHOD.into()),
        };
        let capture = match d.signature["inputs"].as_array().ok_or(BAD)?.as_slice() {
            [_] => Capture::None,
            [_, _] if consumer.needle_first() => Capture::Byte,
            [_, _, _] if matches!(consumer, Consumer::Position { .. }) => Capture::BytePair,
            [_, t] if *t == byte() => Capture::Byte,
            _ if matches!(consumer, Consumer::Position { .. }) => return Err(BAD.into()),
            [_, t] if *t == word() => Capture::Word,
            [_, t] if t["Untagged"]["Scalar"] == "Char" => Capture::Char,
            _ => return Err(BAD.into()),
        };
        let (prefix, start, adapter) = match prefix {
            [before @ .., first]
                if matches!(consumer, Consumer::Any | Consumer::All)
                    && copied::terminal(method) =>
            {
                (before, *first, Some(*start))
            }
            _ => (prefix, *start, None),
        };
        let text = match prefix {
            [] => None,
            [as_bytes] if !consumer.needle_first() || capture == Capture::BytePair => {
                Some(body::as_bytes(source, as_bytes)?)
            }
            _ => return Err(BAD.into()),
        };
        let (copied, callback, index) = if adapter.is_some() {
            (
                Some(id(&args["types"][0]["Untagged"]["Adt"]["id"]).ok_or(METHOD)?),
                ty,
                1,
            )
        } else {
            (None, consumer.callback(args).ok_or(BAD)?, 0)
        };
        let proof = &args["trait_refs"][index]["skip_binder"]["Untagged"];
        let plan = Plan {
            source,
            consumer,
            capture,
            text,
            copied,
            iter,
            tuple: id(&proof["trait_decl_ref"]["generics"]["types"][1]["Untagged"]["Adt"]["id"])
                .ok_or(BAD)?,
            env: id(&callback["Untagged"]["Adt"]["id"]).ok_or(BAD)?,
            callable: id(&proof["trait_decl_ref"]["id"]).ok_or(BAD)?,
            implementation: id(&proof["kind"]["TraitImpl"]["id"]).ok_or(BAD)?,
        };
        plan.check_signature(d)?;
        nominals::unit(source, &tuple(plan.tuple, &[]))?;
        if let Some(site) = adapter {
            plan.copied_dispatch(site, call).ok_or(METHOD)?;
        } else {
            plan.dispatch(call).ok_or(METHOD)?;
        }
        let body = plan.closure_body(&path).ok_or(CLOSURE)?;
        let function = match consumer {
            Consumer::Fold(width) if text.is_none() && capture == Capture::Byte => {
                let initial = plan.fold_root(d, start, call)?;
                let op = plan.fold_predicate(body)?;
                lower::function(width, initial, op)
            }
            Consumer::Fold(_)
            | Consumer::FilterCount
            | Consumer::MapSum(_)
            | Consumer::MapCollect(..) => {
                return Err(BAD.into());
            }
            Consumer::Position { .. } | Consumer::Any | Consumer::All => {
                plan.short_root(d, prefix.first().copied(), start, adapter, call)?;
                let predicate = plan.short_predicate(body)?;
                if text.is_some() || capture == Capture::Char {
                    boundary = Boundary::CheckedRustText;
                }
                if matches!(consumer, Consumer::Position { .. }) {
                    lower::position(&plan, predicate)?
                } else {
                    lower::short_circuit(&plan, predicate)?
                }
            }
        };
        functions.push(function);
    }
    Ok(Some((functions, boundary)))
}
