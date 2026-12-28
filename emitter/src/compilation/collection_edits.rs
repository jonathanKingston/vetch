//! Recognise the standard library operations by declaration identity. Keep
//! copies, borrows, branches, argument order and every mutation in the plan.
use super::{LlbcInput, partition_manifest};
use crate::llbc as l;
use core_ir::collection_edits::{Action, Checked, Function, Kind, Value};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

fn path(meta: &l::ItemMeta) -> String {
    meta.name
        .iter()
        .map(|p| match p {
            l::PathPart::Ident { ident: (name, n) } if n == 0 => name.as_str(),
            l::PathPart::Other(v) if v.get("Impl").is_some() => "#",
            _ => "?",
        })
        .collect::<Vec<_>>()
        .join("::")
}

fn signed(t: &l::Type) -> Result<bool> {
    match t {
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(x))) if x == "I32" => Ok(true),
        t if t.unsigned("U32") => Ok(false),
        _ => Err("mutable Vec dereference requires Vec<u32> or Vec<i32>".into()),
    }
}

fn kind(t: &l::Translated, ty: &l::Type) -> Result<Kind> {
    match ty {
        l::Type::Scalar(l::Scalar::Bool) => Ok(Kind::Bool),
        l::Type::Adt(a)
            if a.builtin.as_deref() == Some("Tuple")
                && a.generics.get("types").is_some_and(Vec::is_empty) =>
        {
            Ok(Kind::Unit)
        }
        l::Type::Adt(a) if a.builtin.as_deref() == Some("Str") => Ok(Kind::Str),
        l::Type::Adt(a) if a.builtin.is_none() => {
            let decl = t
                .type_decls
                .get(a.id)
                .and_then(Option::as_ref)
                .filter(|d| d.def_id == a.id && !d.item_meta.is_local)
                .ok_or("expected standard collection")?;
            match path(&decl.item_meta).as_str() {
                "alloc::string::String"
                    if decl.item_meta.lang_item.as_deref() == Some("String") =>
                {
                    Ok(Kind::String)
                }
                "alloc::vec::Vec" if decl.item_meta.diagnostic_item == "Vec" => {
                    let [elem] = a
                        .generics
                        .get("types")
                        .ok_or("missing vector type")?
                        .as_slice()
                    else {
                        return Err("unsupported vector allocator".into());
                    };
                    let ty: l::Untagged<l::Type> = decode(elem)?;
                    Ok(Kind::Vector {
                        signed: signed(ty.get())?,
                    })
                }
                _ => Err("unknown collection".into()),
            }
        }
        l::Type::Ref(_, inner, m) => match (inner.get(), m) {
            (l::Type::Slice(item, None), l::Mutability::Mut) => Ok(Kind::Slice {
                signed: signed(item.get())?,
            }),
            (ty, m) => match (kind(t, ty)?, m) {
                (Kind::String, l::Mutability::Mut) => Ok(Kind::Cell),
                (Kind::String | Kind::Str, l::Mutability::Shared) => Ok(Kind::Str),
                (k @ Kind::Vector { .. }, l::Mutability::Mut) => Ok(k),
                _ => Err("unsupported collection reference".into()),
            },
        },
        _ => Err("unknown collection edit type".into()),
    }
}

fn decode<T: serde::de::DeserializeOwned>(value: &Json) -> Result<T> {
    serde_json::from_value(value.clone()).map_err(|e| format!("collection edit: {e}"))
}

fn local(p: &l::Place) -> Result<usize> {
    match p.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err("expected direct collection local".into()),
    }
}

fn argument(op: &l::Operand) -> Result<Value> {
    match op {
        l::Operand::Copy(p, _) | l::Operand::Move(p) | l::Operand::Read(p) => {
            Ok(Value::Local(local(p)?))
        }
        l::Operand::Const(c) => match &c.get().kind {
            l::ConstantKind::Bool(b) => Ok(Value::Flag(*b)),
            l::ConstantKind::Char(s) if s.chars().count() == 1 => Ok(Value::Text(s.clone())),
            _ => Err("invalid collection edit constant".into()),
        },
    }
}

struct Lower<'a> {
    t: &'a l::Translated,
    locals: Vec<Kind>,
    loans: BTreeMap<usize, usize>,
    pending: &'a mut BTreeSet<usize>,
}

impl Lower<'_> {
    fn borrow(&mut self, i: usize, borrow: &l::Borrow) -> Result<Action> {
        let mutable = match borrow.kind {
            l::BorrowKind::Shared => false,
            l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut => true,
            _ => return Err("unsupported collection loan".into()),
        };
        let dest = self.locals.get(i).ok_or("missing loan destination")?;
        if mutable != matches!(dest, Kind::Cell | Kind::Vector { .. } | Kind::Slice { .. }) {
            return Err("inconsistent collection loan mutability".into());
        }
        let source = match &borrow.place.kind {
            l::PlaceKind::Local(id) => *id,
            l::PlaceKind::Projection(p, l::Projection::Deref) => local(p)?,
            l::PlaceKind::Global(g) if !mutable => {
                let item = self
                    .t
                    .global_decls
                    .get(g.id)
                    .and_then(Option::as_ref)
                    .filter(|d| d.def_id == g.id && d.global_kind == "AnonConst")
                    .ok_or("missing string constant")?;
                let c: l::Untagged<l::Constant> = decode(&item.value)?;
                if let l::ConstantKind::Str(s) = &c.get().kind
                    && kind(self.t, c.get().ty.get())? == Kind::Str
                {
                    return Ok(Action::Bind(i, Value::Text(s.clone())));
                }
                return Err("invalid static text".into());
            }
            _ => return Err("unsupported collection edit projection".into()),
        };
        if mutable && self.locals.get(source) == Some(&Kind::String) {
            self.loans.insert(i, source);
            return Ok(Action::Borrow(i, source));
        }
        if let Some(owner) = self.loans.get(&source).copied() {
            self.loans.insert(i, owner);
        }
        Ok(Action::Bind(i, Value::Local(source)))
    }

    fn call(&mut self, c: &l::CallStatement) -> Result<Action> {
        let dest = local(&c.dest)?;
        let l::Function::Regular(r) = &c.call.func;
        let l::FunctionKind::Fun(id) = r.kind;
        let f = self
            .t
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|f| {
                f.def_id == id && !f.item_meta.is_extern && f.item_meta.has_errors != Some(true)
            })
            .ok_or("invalid collection callee")?;
        let sig: l::Signature = decode(&f.signature)?;
        if c.call.safety != "Inherit"
            || sig.is_unsafe != false
            || sig.abi != "Rust"
            || sig.is_variadic
            || sig.inputs.len() != c.call.args.len()
        {
            return Err("invalid collection call signature".into());
        }
        let args: Vec<_> = c.call.args.iter().map(argument).collect::<Result<_>>()?;
        if f.item_meta.is_local {
            self.pending.insert(id);
            let write_back = args.iter().find_map(|v| match v {
                Value::Local(i) => self.loans.get(i).map(|&owner| (*i, owner)),
                _ => None,
            });
            if let Some((_, owner)) = write_back {
                self.loans.retain(|_, v| *v != owner);
            }
            return Ok(Action::Call {
                dest,
                function: id,
                args,
                write_back,
            });
        }
        let name = path(&f.item_meta);
        if f.body != "Opaque" {
            return Err("expected opaque library method".into());
        }
        match (name.as_str(), args.as_slice()) {
            ("alloc::string::#::clear", [Value::Local(cell)]) => Ok(Action::Clear(dest, *cell)),
            (
                "alloc::string::#::push_str"
                | "alloc::string::#::add_assign"
                | "alloc::string::#::push",
                [Value::Local(cell), value],
            ) => Ok(Action::Append(dest, *cell, value.clone())),
            ("alloc::string::#::clone" | "alloc::string::#::deref", [v]) => {
                Ok(Action::Bind(dest, v.clone()))
            }
            ("alloc::vec::#::deref_mut" | "alloc::slice::#::sort", [Value::Local(src)]) => {
                let ty: l::Untagged<l::Type> = decode(
                    r.generics
                        .get("types")
                        .and_then(|v| v.first())
                        .ok_or("missing vector element")?,
                )?;
                let sign = signed(ty.get())?;
                if name.ends_with("::sort")
                    && self.locals.get(*src) == Some(&Kind::Slice { signed: sign })
                {
                    Ok(Action::Sort(dest, *src))
                } else if name.ends_with("::deref_mut")
                    && self.locals.get(*src) == Some(&Kind::Vector { signed: sign })
                {
                    Ok(Action::Bind(dest, Value::Local(*src)))
                } else {
                    Err("inconsistent vector method".into())
                }
            }
            _ => Err(format!("unsupported collection edit call {name}")),
        }
    }

    fn block(&mut self, block: &l::Block, root: bool) -> Result<Vec<Action>> {
        use l::StatementKind::*;
        let mut actions = vec![];
        let mut returned = false;
        for st in &block.statements {
            if returned {
                return Err("statement after collection return".into());
            }
            actions.push(match &st.kind {
                StorageLive(_) | StorageDead(_) | PlaceMention(_) | Borrowck(_) => continue,
                Return if root => {
                    returned = true;
                    continue;
                }
                Assign(p, rv) => {
                    let i = local(p)?;
                    match rv {
                        l::Rvalue::Ref(b) => self.borrow(i, b)?,
                        l::Rvalue::Use(op, _) => Action::Bind(i, argument(op)?),
                        l::Rvalue::Aggregate(l::Aggregate::Adt(a, None, None), fields)
                            if a.builtin.as_deref() == Some("Tuple") && fields.is_empty() =>
                        {
                            Action::Bind(i, Value::Unit)
                        }
                        _ => return Err("unsupported collection edit assignment".into()),
                    }
                }
                Call(c) => self.call(c)?,
                Switch(s) => {
                    let l::Scrutinee::Value(v) = &s.data.scrutinee else {
                        return Err("expected bool".into());
                    };
                    let Value::Local(i) = argument(v)? else {
                        return Err("expected bool local".into());
                    };
                    let [(c, idx)] = s.data.branches.as_slice() else {
                        return Err("expected boolean branch".into());
                    };
                    let l::ConstantKind::Bool(flag) = c.get().kind else {
                        return Err("expected boolean choice".into());
                    };
                    let other = s.data.fallback.ok_or("missing branch")?;
                    if s.branches.len() != 2
                        || *idx > 1
                        || other != 1 - *idx
                        || !self.loans.is_empty()
                    {
                        return Err("invalid collection branch".into());
                    }
                    let yes = if flag { *idx } else { other };
                    let yes_body = self.block(&s.branches[yes], false)?;
                    let no_body = self.block(&s.branches[1 - yes], false)?;
                    Action::Branch(i, yes_body, no_body)
                }
                Drop {
                    place,
                    fn_ptr,
                    kind,
                    ..
                } if kind == "Conditional" => {
                    let id = fn_ptr["kind"]["Fun"].as_u64().ok_or("missing drop glue")? as usize;
                    let glue = self
                        .t
                        .fun_decls
                        .get(id)
                        .and_then(Option::as_ref)
                        .filter(|d| {
                            d.def_id == id
                                && !d.item_meta.is_local
                                && d.item_meta.name.last().is_some_and(l::PathPart::drop_glue)
                        })
                        .ok_or("invalid collection drop glue")?;
                    let owner = match self.locals.get(local(place)?) {
                        Some(Kind::String) => "alloc::string::String::",
                        Some(Kind::Vector { .. }) => "alloc::vec::Vec::",
                        _ => return Err("unsupported collection drop".into()),
                    };
                    if !path(&glue.item_meta).starts_with(owner) {
                        return Err("incorrect collection destructor".into());
                    }
                    continue;
                }
                _ => return Err("unsupported collection edit statement".into()),
            });
        }
        if root && !returned {
            return Err("missing collection return".into());
        }
        Ok(actions)
    }
}

pub(super) fn compile(input: &LlbcInput<'_>, spec: &[u8]) -> Result<Option<Checked>> {
    let t = &input.source()?.translated;
    let methods = t
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| {
            !d.item_meta.is_local
                && d.item_meta
                    .name
                    .last()
                    .and_then(l::PathPart::ident)
                    .is_some_and(|n| n.starts_with("sort"))
        })
        .map(|d| path(&d.item_meta))
        .collect::<Vec<_>>();
    let mut_string = t.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.signature["inputs"].as_array().is_some_and(|args| {
                args.iter().any(|x| {
                    x["Untagged"]["Ref"][2] == "Mut"
                        && decode::<l::Untagged<l::Type>>(x)
                            .is_ok_and(|ty| kind(t, ty.get()) == Ok(Kind::Cell))
                })
            })
    });
    if !mut_string
        && !methods
            .iter()
            .any(|p| p.starts_with("alloc::slice::#::sort"))
    {
        return Ok(None);
    }
    if methods
        .iter()
        .any(|p| p.starts_with("alloc::slice::#::sort_by"))
    {
        return Err("custom slice sort comparators and keys are unsupported".into());
    }
    let manifest = partition_manifest(spec)?;
    input.checked(&manifest)?;
    let mut pending = BTreeSet::new();
    let mut functions = BTreeMap::new();
    let mut exports = vec![];
    for export in &manifest.exports {
        let root = manifest
            .roots
            .get(export.function)
            .ok_or("unknown collection export")?;
        let d = t
            .fun_decls
            .iter()
            .flatten()
            .find(|d| {
                d.item_meta.is_local
                    && d.item_meta.attr_info.public
                    && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root)
            })
            .ok_or("missing collection root")?;
        pending.insert(d.def_id);
        exports.push((d.def_id, export.name.clone()));
    }
    while let Some(id) = pending.pop_first() {
        if functions.contains_key(&id) {
            continue;
        }
        let d = t
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|d| {
                d.def_id == id
                    && d.item_meta.is_local
                    && d.src == "Normal"
                    && !d.item_meta.is_extern
                    && d.item_meta.has_errors != Some(true)
            })
            .ok_or("invalid collection function")?;
        let sig: l::Signature = decode(&d.signature)?;
        let l::Body::Structured(b) = decode(&d.body)? else {
            return Err("missing collection body".into());
        };
        let arguments = b.locals.arg_count;
        let locals = b
            .locals
            .locals
            .iter()
            .enumerate()
            .map(|(i, x)| {
                if i != x.index {
                    return Err("unexpected collection local index".into());
                }
                kind(t, x.ty.get())
            })
            .collect::<Result<Vec<_>>>()?;
        if sig.is_unsafe != false
            || sig.is_variadic
            || sig.abi != "Rust"
            || sig.inputs.len() != arguments
            || locals.first() != Some(&kind(t, sig.output.get())?)
            || sig
                .inputs
                .iter()
                .enumerate()
                .any(|(i, ty)| kind(t, ty.get()).ok().as_ref() != locals.get(i + 1))
        {
            return Err("unsupported collection edit signature".into());
        }
        let mut lower = Lower {
            t,
            locals,
            loans: BTreeMap::new(),
            pending: &mut pending,
        };
        let body = lower.block(&b.body, true)?;
        functions.insert(
            id,
            Function {
                arguments,
                locals: lower.locals,
                body,
            },
        );
    }
    Checked::new(functions, exports)
        .map(Some)
        .map_err(String::from)
}
