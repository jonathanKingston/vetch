//! Closed equality-only BTreeMap<String, u32> roots. The frontend erases
//! reborrows only after checking a single receiver, the exact standard
//! methods and their cleanup. No host target or user-defined comparator
//! can supply a map or a key operation.
use super::{BoundarySpec, checked_llbc, checked_manifest, word_vectors::public_root};
use crate::{
    llbc as l,
    scalar_core::{dispatch_prefix::nominals, owned_text},
};
use core_ir::{
    self as c,
    text_maps::{Entry, OLD_VALUE, SIZE, WORD},
};
use serde_json::{Value, json};
use std::collections::BTreeSet;
mod calls;
mod lower;

type Result<T> = std::result::Result<T, String>;
const INVALID: &str = "invalid standard text map root";
const UNSUPPORTED: &str = "unsupported: unsupported owned record";
const PATH: &[&str] = &["alloc", "collections", "btree", "map", "BTreeMap"];

fn path(parts: &[l::PathPart], names: &[&str]) -> bool {
    parts.len() == names.len()
        && parts.iter().zip(names).all(
            |(part, name)| matches!(part, l::PathPart::Ident { ident: (s,n) } if s==name && n==0),
        )
}

fn map_decl(d: &l::TypeDeclaration) -> bool {
    !d.item_meta.is_local && path(&d.item_meta.name, PATH)
}

/// Signature selection is only a hint. All authority is checked below.
pub fn map_type(source: &l::Source, ty: &l::Type) -> bool {
    let ty = if let l::Type::Ref(_, base, _) = ty {
        base.get()
    } else {
        ty
    };
    matches!(ty,l::Type::Adt(a) if source.translated.type_decls.get(a.id).and_then(Option::as_ref).is_some_and(map_decl))
}

pub(super) fn selected(source: &l::Source, sig: &l::Signature) -> bool {
    sig.inputs
        .iter()
        .chain([&sig.output])
        .any(|t| map_type(source, t.get()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Map,
    Borrow(bool),
    Text,
    String,
    Flag,
    Word,
    Size,
    Prior,
}
impl Ty {
    fn core(self) -> Result<c::Type> {
        Ok(match self {
            Self::Text | Self::String => c::Type::Str,
            Self::Flag => c::Type::Bool,
            Self::Word => WORD,
            Self::Size => SIZE,
            Self::Prior => OLD_VALUE,
            _ => return Err(INVALID.into()),
        })
    }
}

struct Types<'a> {
    source: &'a l::Source,
    map: usize,
    allocator: usize,
    string: usize,
    view: Option<usize>,
    option: Option<usize>,
    text: owned_text::Intrinsics,
}

impl<'a> Types<'a> {
    fn new(source: &'a l::Source) -> Result<Self> {
        let t = &source.translated;
        if t.fun_decls.iter().enumerate().any(|(i, d)| {
            d.as_ref()
                .is_some_and(|d| d.def_id != i || d.item_meta.is_extern)
        }) || t
            .type_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
            || t.trait_decls
                .iter()
                .enumerate()
                .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        {
            return Err(INVALID.into());
        }
        let foreign = |names: &[&str]| {
            let mut matching = t
                .type_decls
                .iter()
                .flatten()
                .filter(|d| path(&d.item_meta.name, names));
            let d = matching.next().ok_or(INVALID)?;
            if matching.next().is_some()
                || d.item_meta.is_local
                || d.item_meta.is_extern
                || d.src != "Normal"
                || d.item_meta.opacity != "Foreign"
            {
                return Err(INVALID);
            }
            Ok(d)
        };
        let map = foreign(PATH)?;
        let allocator = foreign(&["alloc", "alloc", "Global"])?;
        let string = foreign(&["alloc", "string", "String"])?;
        if map.kind != "Opaque"
            || map.item_meta.diagnostic_item != "BTreeMap"
            || allocator.item_meta.lang_item.as_deref() != Some("GlobalAlloc")
            || allocator.kind != json!({"Struct":[]})
            || allocator.generics.values().any(|a| !a.is_empty())
            || string.kind != "Opaque"
            || string.item_meta.lang_item.as_deref() != Some("String")
            || string.generics.values().any(|a| !a.is_empty())
            || map.generics.get("types").is_none_or(|v| v.len() != 3)
            || map
                .generics
                .iter()
                .any(|(key, values)| key != "types" && !values.is_empty())
        {
            return Err(INVALID.into());
        }
        let view = t
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.src == json!({"Builtin":"Str"}))
            .map(|d| d.def_id);
        let mut text = owned_text::Intrinsics::identify(source)?;
        if let Some(id) = view {
            text.standalone_text(source, id)?;
        }
        Ok(Self {
            source,
            map: map.def_id,
            allocator: allocator.def_id,
            string: string.def_id,
            option: l::option_schema::identify(source)?,
            view,
            text,
        })
    }

    fn ty(&self, ty: &l::Type) -> Result<Ty> {
        Ok(match ty {
            l::Type::Adt(a) if a.id == self.map => {
                if a.builtin.is_some()
                    || serde_json::to_value(&a.generics).ok()
                        != Some(calls::args(vec![
                            calls::adt(self.string, vec![]),
                            calls::word(),
                            calls::adt(self.allocator, vec![]),
                        ]))
                {
                    return Err(UNSUPPORTED.into());
                }
                Ty::Map
            }
            l::Type::Ref(_, base, access)
                if map_type(self.source, base.get()) && self.ty(base.get())? == Ty::Map =>
            {
                Ty::Borrow(*access == l::Mutability::Mut)
            }
            l::Type::Ref(_, base, l::Mutability::Shared) if self.text.canonical_str(base.get()) => {
                Ty::Text
            }
            l::Type::Scalar(l::Scalar::Bool) => Ty::Flag,
            l::Type::Adt(a) if Some(a.id) == self.option => {
                let d = self.source.translated.type_decls[a.id]
                    .as_ref()
                    .ok_or(INVALID)?;
                if !l::option_schema::payload(d, a)?.is_some_and(|p| p.get().unsigned("U32")) {
                    return Err(UNSUPPORTED.into());
                }
                Ty::Prior
            }
            _ if ty.unsigned("U32") => Ty::Word,
            _ if ty.unsigned("Usize") => Ty::Size,
            _ if self.text.is_string(ty) => Ty::String,
            _ => return Err(INVALID.into()),
        })
    }
}

const TOKEN: &str = "{ readonly [$mapKind]: \"u32\" }";
fn declaration(ty: c::Type) -> Result<&'static str> {
    Ok(match ty {
        WORD | SIZE => "number",
        c::Type::Bool => "boolean",
        c::Type::Str => "string",
        OLD_VALUE => "null | { value: number }",
        _ => return Err(INVALID.into()),
    })
}

pub(super) fn compile(input: &[u8], spec: &[u8]) -> Result<(Vec<Entry>, String)> {
    let manifest = checked_manifest(spec)?;
    if !matches!(
        manifest.boundary,
        BoundarySpec::Scalars | BoundarySpec::Options
    ) || !manifest.payload_views.is_empty()
        || manifest.roots.is_empty()
        || manifest.roots.len() != manifest.exports.len()
    {
        return Err(INVALID.into());
    }
    let (source, width) = checked_llbc(input, &manifest)?;
    let types = Types::new(&source)?;
    let mut entries = vec![];
    let mut names = BTreeSet::new();
    let mut declarations = String::from("declare const $mapKind: unique symbol;\n");
    for (i, export) in manifest.exports.into_iter().enumerate() {
        if i != export.function
            || backend_js::validate_export_name(&export.name).is_err()
            || export.name == "then"
            || export.name.starts_with('$')
            || !names.insert(export.name.clone())
        {
            return Err(INVALID.into());
        }
        let d = public_root(&source, &manifest.roots[i])?;
        let entry = lower::entry(&types, d, export.name.clone(), width)?;
        let kernel = entry.core().functions()[0].ir();
        let mut inputs = kernel
            .parameters
            .iter()
            .map(|&ty| declaration(ty))
            .collect::<Result<Vec<_>>>()?;
        let result = if let Some(slot) = entry.receiver() {
            inputs.insert(slot, TOKEN);
            declaration(kernel.result)?
        } else {
            TOKEN
        };
        let params = inputs
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("v{}: {ty}", i + 1))
            .collect::<Vec<_>>()
            .join(", ");
        if backend_js::is_binding_name(&export.name) {
            declarations.push_str(&format!(
                "export function {}({params}): {result};\n",
                export.name
            ));
        } else {
            // A private prefix distinct from the scalar section's $Export
            // aliases keeps independently checked declaration fragments disjoint.
            let local = format!("$MapExport{i}");
            declarations.push_str(&format!(
                "declare function {local}({params}): {result};\nexport {{ {local} as {} }};\n",
                export.name
            ));
        }
        entries.push(entry);
    }
    Ok((entries, declarations))
}

/// Homogeneous roots use the same closed section as mixed modules.
pub fn emit(source: &l::Source, input: &[u8], spec: &[u8]) -> Result<Option<(String, String)>> {
    if !source.translated.type_decls.iter().flatten().any(map_decl) {
        return Ok(None);
    }
    let manifest = checked_manifest(spec)?;
    if !source.translated.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && d.item_meta.attr_info.public
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|s| manifest.roots.iter().any(|r| r == s))
            && serde_json::from_value::<l::Signature>(d.signature.clone())
                .is_ok_and(|sig| selected(source, &sig))
    }) {
        return Ok(None);
    }
    let (entries, declarations) = compile(input, spec)?;
    let names = manifest
        .exports
        .into_iter()
        .map(|e| e.name)
        .collect::<Vec<_>>();
    let js = backend_js::ClosedModule::new(entries[0].core().profile())
        .with_text_maps(&entries)
        .and_then(|m| m.finish(&names))
        .map_err(|e| e.to_string())?;
    Ok(Some((js.source().into(), declarations)))
}
