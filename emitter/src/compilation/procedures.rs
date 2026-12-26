//! Closed scalar APIs with private products, static closures and iterators,
//! and explicitly requested fixed buffers. This frontend resolves all
//! calls before handing a typed, host-free procedure graph to Core.
use super::{LlbcInput, llbc_profile};
use crate::{llbc as l, llbc_specialization};
use core_ir::procedures::*;
use serde::Deserialize;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};

mod calls;
mod cleanup;
mod types;
use types::*;

type Result<T> = std::result::Result<T, String>;

fn decode<T: serde::de::DeserializeOwned>(v: &Json) -> Result<T> {
    serde_json::from_value(v.clone()).map_err(|e| format!("procedure source: {e}"))
}

fn path(meta: &l::ItemMeta) -> String {
    meta.name
        .iter()
        .map(|part| match part {
            l::PathPart::Ident { ident: (s, n) } if n == 0 => s.as_str(),
            l::PathPart::Other(v) if v.get("Impl").is_some() => "#",
            l::PathPart::Builtin { builtin: (s, _) } if s == "Closure" => "{closure}",
            _ => "?",
        })
        .collect::<Vec<_>>()
        .join("::")
}

fn flag(v: &Json) -> Result<usize> {
    v.as_u64()
        .and_then(|x| usize::try_from(x).ok())
        .ok_or_else(|| "invalid declaration index".into())
}

/// Only a selected graph mixing local generics with private payloads needs
/// this frontend. A declaration outside that graph must not choose the ABI.
fn eligible(t: &l::Translated, mut pending: Vec<Id>, extended_scalars: bool) -> bool {
    let mut seen = BTreeSet::new();
    let (mut generic, mut payload) = (false, false);
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(Some(d)) = t.fun_decls.get(id) else {
            continue;
        };
        if !d.item_meta.is_local || d.item_meta.is_extern {
            continue;
        }
        generic |= d.generics.get("types").is_some_and(|p| !p.is_empty());
        if let Some(locals) = d.body["Structured"]["locals"]["locals"].as_array() {
            for local in locals {
                let Ok(id) = flag(&local["ty"]["Untagged"]["Adt"]["id"]) else {
                    continue;
                };
                let Some(Some(ty)) = t.type_decls.get(id) else {
                    continue;
                };
                payload |= if ty.item_meta.is_local {
                    ty.kind["Enum"].as_array().is_some_and(|arms| {
                        arms.iter().any(|a| {
                            a["fields"]
                                .as_array()
                                .is_some_and(|fields| !fields.is_empty())
                        })
                    })
                } else {
                    // Preserve the existing closure/Option frontend and its
                    // certified layout for ordinary scalar signatures.
                    extended_scalars
                        && matches!(
                            path(&ty.item_meta).as_str(),
                            "core::option::Option" | "core::result::Result"
                        )
                };
            }
        }
        if generic && payload {
            return true;
        }
        llbc_specialization::direct_calls(&d.body, &mut pending);
    }
    false
}

/// Use the exact identities approved by the bindings adapter. Reconstructing
/// a crate-level path here would lose module and re-export information.
pub fn mixed(input: &LlbcInput<'_>, selected: &[(Id, String, String)]) -> Result<Option<Checked>> {
    let src = input.source()?;
    let t = &src.translated;
    if selected.is_empty()
        || !t
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_local && d.generics.get("types").is_some_and(|p| !p.is_empty()))
    {
        return Ok(None);
    }
    let mut exports = Vec::new();
    let mut extended_scalars = false;
    for (id, name, export) in selected {
        let d = t
            .fun_decls
            .get(*id)
            .and_then(Option::as_ref)
            .filter(|d| {
                d.def_id == *id
                    && d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && d.item_meta.attr_info.public
                    && d.src == "Normal"
                    && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name.as_str())
            })
            .ok_or("invalid procedure selection")?;
        let Some(inputs) = d.signature["inputs"].as_array() else {
            return Ok(None);
        };
        for ty in inputs.iter().chain([&d.signature["output"]]) {
            let Some(scalar) = ty["Untagged"].get("Scalar") else {
                return Ok(None);
            };
            extended_scalars |=
                matches!(scalar["Integer"]["Unsigned"].as_str(), Some("U8" | "U64"));
        }
        exports.push((*id, export.clone()));
    }
    if !eligible(t, exports.iter().map(|e| e.0).collect(), extended_scalars) {
        return Ok(None);
    }
    llbc_profile(src)?;
    compile(input.bytes, exports, None, false).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Buffers {
    fixed_arrays: bool,
    dependency_root: Option<String>,
    byte_wrapper: Option<Wrapper>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Wrapper {
    entry: String,
    external: String,
    state_words: u32,
    block_bytes: u32,
}

fn path_element(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

pub fn buffers(bytes: &[u8], config: &[u8]) -> Result<Checked> {
    let b: Buffers =
        serde_json::from_slice(config).map_err(|e| format!("fixed array bindings: {e}"))?;
    if !b.fixed_arrays || (b.byte_wrapper.is_some() && b.dependency_root.is_none()) {
        return Err("invalid fixed array profile".into());
    }
    let job = LlbcInput::new(bytes);
    let t = &job.source()?.translated;
    let mut exports = vec![];
    let mut dep = None;
    if let Some(root) = b.dependency_root {
        let (owner, name) = root.split_once("::").ok_or("expected dependency path")?;
        if owner == t.crate_name
            || owner.is_empty()
            || name.is_empty()
            || !root.split("::").all(path_element)
        {
            return Err("invalid dependency root".into());
        }
        if let Some(ref w) = b.byte_wrapper
            && (!w.external.split("::").all(path_element)
                || w.external.split("::").next() != Some(owner)
                || !path_element(&w.entry)
                || w.entry == "then"
                || !(1..=65536).contains(&w.state_words)
                || !(1..=65536).contains(&w.block_bytes))
        {
            return Err("invalid wrapper linkage".into());
        }
        let id = public(t, &root, false)?;
        exports.push((id, name.rsplit("::").next().unwrap_or(name).to_string()));
        dep = Some(owner.to_owned());
    } else {
        for f in
            t.fun_decls.iter().flatten().filter(|f| {
                f.src == "Normal" && f.item_meta.is_local && f.item_meta.attr_info.public
            })
        {
            let name = f
                .item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .ok_or("invalid buffer entry")?;
            let id = public(t, &format!("{}::{name}", t.crate_name), true)?;
            exports.push((id, name.to_owned()));
        }
    }
    let unit = compile(bytes, exports, dep, true)?;
    if let Some(w) = b.byte_wrapper {
        let e = &unit.exports()[0];
        if e.result.is_some()
            || e.inputs
                != [
                    Input::Fixed {
                        byte: false,
                        length: w.state_words,
                        mutable: true,
                    },
                    Input::Blocks {
                        length: w.block_bytes,
                    },
                ]
        {
            return Err("wrapper and kernel signatures disagree".into());
        }
    }
    Ok(unit)
}

fn public(t: &l::Translated, root: &str, local: bool) -> Result<usize> {
    let mut matches = t.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local == local
            && d.item_meta.attr_info.public
            && d.src == "Normal"
            && path(&d.item_meta) == root
    });
    let first = matches
        .next()
        .ok_or_else(|| format!("missing public root {root}"))?;
    if matches.next().is_some() {
        return Err("ambiguous public procedure".into());
    }
    Ok(first.def_id)
}

fn compile(
    input: &[u8],
    exports: Vec<(Id, String)>,
    dependency: Option<String>,
    buffers: bool,
) -> Result<Checked> {
    let mut doc: l::wire::File = serde_json::from_slice(input).map_err(|e| e.to_string())?;
    if doc.translated["runtime_checks"]["overflow_checks"] != true {
        return Err("closed procedures require checked arithmetic".into());
    }
    llbc_specialization::specialize_procedures(&mut doc.translated)?;
    let src = l::Source::try_from(doc).map_err(|e| e.to_string())?;
    if llbc_profile(&src)? != core_ir::PointerWidth::Bits64 {
        return Err("closed procedures require a 64-bit target".into());
    }
    let mut lower = Lower {
        t: &src.translated,
        dependency,
        pending: exports.iter().map(|e| e.0).collect(),
        buffers,
        layouts: BTreeMap::new(),
        locals: vec![],
    };
    let mut functions = BTreeMap::new();
    while let Some(id) = lower.pending.pop_first() {
        if functions.contains_key(&id) {
            continue;
        }
        if functions.len() >= 512 {
            return Err("too many closed procedures".into());
        }
        let f = lower
            .function(id)
            .map_err(|e| format!("function {id}: {e}"))?;
        functions.insert(id, f);
    }
    Checked::new(functions, lower.layouts, exports, buffers)
}

struct Lower<'a> {
    t: &'a l::Translated,
    dependency: Option<String>,
    pending: BTreeSet<Id>,
    buffers: bool,
    layouts: Layouts,
    locals: Vec<Type>,
}

impl<'a> Lower<'a> {
    fn body_allowed(&self, d: &l::Declaration) -> bool {
        match &self.dependency {
            None => d.item_meta.is_local,
            Some(dep) => {
                !d.item_meta.is_local
                    && d.item_meta.name.first().and_then(l::PathPart::ident) == Some(dep)
            }
        }
    }
    fn declaration(&self, id: usize) -> Result<&'a l::Declaration> {
        self.t
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| {
                d.def_id == id && !d.item_meta.is_extern && d.item_meta.has_errors == Some(false)
            })
            .ok_or_else(|| format!("bad procedure identity {id}"))
    }
    fn function(&mut self, id: usize) -> Result<Function> {
        let d = self.declaration(id)?;
        if !self.body_allowed(d) {
            return Err("procedure outside selected crate".into());
        }
        let sig: l::Signature = decode(&d.signature)?;
        let closure = sig.abi == "RustCall" && self.closure_method(d);
        if sig.is_unsafe != false || sig.is_variadic || !(sig.abi == "Rust" || closure) {
            return Err(format!("invalid procedure ABI at {}", path(&d.item_meta)));
        }
        let l::Body::Structured(body) = decode(&d.body)? else {
            return Err("missing procedure body".into());
        };
        let args = body.locals.arg_count;
        let mut locals = vec![];
        for (i, local) in body.locals.locals.iter().enumerate() {
            if local.index != i {
                return Err("inconsistent procedure local index".into());
            }
            locals.push(self.ty(local.ty.get())?);
        }
        if args != sig.inputs.len()
            || locals.first() != Some(&self.ty(sig.output.get())?)
            || locals.get(1..=args) != Some(self.types(&sig.inputs)?.as_slice())
        {
            return Err("inconsistent procedure signature".into());
        }
        self.locals = locals;
        let body = self.block(&body.body)?;
        let locals = std::mem::take(&mut self.locals);
        Ok(Function { args, locals, body })
    }
    fn global(&mut self, g: &l::GlobalRef) -> Result<Operand> {
        let d = self
            .t
            .global_decls
            .get(g.id)
            .and_then(Option::as_ref)
            .filter(|d| self.buffers && d.def_id == g.id && d.global_kind == "NamedConst")
            .ok_or("invalid array constant")?;
        let call = &d.value["Untagged"]["kind"]["Call"];
        let id = flag(&call[0]["kind"]["Fun"])?;
        let f = self.declaration(id)?;
        if !self.body_allowed(f)
            || f.src["GlobalInitializer"]["id"] != g.id
            || !call[1].as_array().is_some_and(Vec::is_empty)
        {
            return Err("invalid array initializer".into());
        }
        self.pending.insert(id);
        Ok(Operand::Constant(id))
    }
    fn operand(&mut self, op: &l::Operand) -> Result<Operand> {
        let p = match op {
            l::Operand::Const(c) => return Ok(Operand::Literal(literal(c.get())?)),
            l::Operand::Copy(p, _) | l::Operand::Move(p) | l::Operand::Read(p) => p,
        };
        if let l::PlaceKind::Global(g) = &p.kind {
            let v = self.global(g)?;
            let global = self.t.global_decls[g.id]
                .as_ref()
                .ok_or("missing array constant")?;
            let declared: l::Untagged<l::Type> = decode(&global.ty)?;
            if self.ty(declared.get())? != self.ty(p.ty.get())? {
                return Err("invalid constant type".into());
            }
            return Ok(v);
        }
        if matches!(op, l::Operand::Read(_)) {
            return Err("expected constant read".into());
        }
        let loc = self.place(p)?;
        Ok(
            if matches!(op, l::Operand::Copy(..))
                && matches!(p.ty.get(), l::Type::Array(..) | l::Type::Adt(_))
            {
                Operand::Copy(loc)
            } else {
                Operand::Load(loc)
            },
        )
    }
    fn operands(&mut self, ops: &[l::Operand]) -> Result<Vec<Operand>> {
        ops.iter().map(|x| self.operand(x)).collect()
    }
    fn expression(&mut self, rv: &l::Rvalue) -> Result<Expression> {
        use l::Rvalue::*;
        Ok(match rv {
            Use(v, _) => Expression::Use(self.operand(v)?),
            Ref(b) => {
                let mutable = match b.kind {
                    l::BorrowKind::Shared | l::BorrowKind::Shallow => false,
                    l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut => true,
                    _ => return Err("unexpected procedure borrow".into()),
                };
                Expression::Borrow {
                    source: self.place(&b.place)?,
                    mutable,
                }
            }
            Aggregate(l::Aggregate::Array(..), items) => Expression::Array(self.operands(items)?),
            Aggregate(l::Aggregate::Adt(_, variant, None), items) => {
                Expression::Product(*variant, self.operands(items)?)
            }
            BinaryOp(op, a, b) => {
                let t = scalar(a.ty())?;
                let (op, mode) = binary(op, t)?;
                Expression::Binary(t, op, mode, self.operand(a)?, self.operand(b)?)
            }
            UnaryOp(op, v) => {
                let from = scalar(v.ty())?;
                let arg = self.operand(v)?;
                match op {
                    l::UnaryOp::Cast(t) => Expression::Cast(from, scalar(t)?, arg),
                    l::UnaryOp::Neg(l::Overflow::Panic) if from == Scalar::I32 => {
                        Expression::Neg(from, arg)
                    }
                    l::UnaryOp::Neg(l::Overflow::Wrap) if from == Scalar::F64 => {
                        Expression::Neg(from, arg)
                    }
                    l::UnaryOp::Not if matches!(from, Scalar::Bool | Scalar::U32 | Scalar::I32) => {
                        Expression::Not(from, arg)
                    }
                    _ => return Err("invalid procedure unary operation".into()),
                }
            }
            _ => return Err("unsupported procedure expression".into()),
        })
    }

    fn block(&mut self, b: &l::Block) -> Result<Vec<Step>> {
        use l::StatementKind::*;
        let mut out = vec![];
        for s in &b.statements {
            out.push(match &s.kind {
                StorageLive(id) | StorageDead(id) => Step::Clear(*id),
                PlaceMention(_) | Borrowck(_) => continue,
                Assign(p, rv) => {
                    if let l::Rvalue::Aggregate(l::Aggregate::Adt(a, ..), _) = rv
                        && self.adt(a)? != self.ty(p.ty.get())?
                    {
                        return Err("inconsistent procedure constructor".into());
                    }
                    Step::Set(self.place(p)?, self.expression(rv)?)
                }
                Call(c) => Step::Set(self.place(&c.dest)?, self.call(c)?),
                Switch(sw) => {
                    let (test, discriminant) = match &sw.data.scrutinee {
                        l::Scrutinee::Value(v) => (self.operand(v)?, false),
                        l::Scrutinee::Discriminant(p) => (Operand::Load(self.place(p)?), true),
                    };
                    let mut cases = vec![];
                    for (c, idx) in &sw.data.branches {
                        let k = match c.get().kind {
                            l::ConstantKind::Discriminant(ref a, id) if discriminant => {
                                let l::Scrutinee::Discriminant(p) = &sw.data.scrutinee else {
                                    unreachable!()
                                };
                                if self.adt(a)? != self.ty(p.ty.get())? {
                                    return Err("inconsistent discriminant type".into());
                                }
                                Literal::Integer(Scalar::U32, id as i128)
                            }
                            _ if discriminant => return Err("expected enum discriminant".into()),
                            _ => literal(c.get())?,
                        };
                        cases.push((k, *idx));
                    }
                    Step::Switch {
                        test,
                        discriminant,
                        cases,
                        fallback: sw.data.fallback,
                        arms: sw
                            .branches
                            .iter()
                            .map(|b| self.block(b))
                            .collect::<Result<_>>()?,
                    }
                }
                Loop(inner) => Step::Loop(self.block(inner)?),
                Continue(i) => Step::Continue(*i),
                Break(i) => Step::Break(*i),
                Return => Step::Return,
                Drop { .. } => {
                    self.inert_drop(&s.kind, false)?;
                    continue;
                }
                _ => return Err("unsupported procedure effect".into()),
            });
        }
        Ok(out)
    }
}
