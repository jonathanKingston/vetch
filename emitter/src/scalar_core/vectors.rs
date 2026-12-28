//! Decode and validate pinned Charon metadata for standard vector operations.
#![allow(dead_code)] // Shared-unit admission, not used by the legacy executable.
use super::{Result, l};
use serde_json::{Value, json};
use std::collections::BTreeMap;
pub(super) mod accumulator;
pub(crate) mod bounded_map;
mod drop_glue;
pub(crate) mod external_remove;
pub(super) mod fresh_rows;
pub(crate) mod index;
pub(crate) mod length;
mod literals;
pub(crate) mod private_observation;
pub(crate) mod projected_push;
mod push_intrinsic;
pub(super) mod returned;
pub(crate) mod word_arguments;

#[derive(Default)]
pub(crate) struct Intrinsics {
    vector: Option<l::Id>,
    constructors: BTreeMap<l::Id, Result<()>>,
    lengths: BTreeMap<l::Id, Result<()>>,
    pushes: BTreeMap<l::Id, Result<push_intrinsic::Witness>>,
    indices: BTreeMap<l::Id, Result<index::IndexWitness>>,
    pub(super) panic_in_cleanup: Option<l::Id>,
    drop_glue: BTreeMap<l::Id, Result<()>>,
    global_allocator: Option<l::Id>,
}

fn args(element: Value) -> Value {
    json!({"regions":[],"types":[element],"const_generics":[],"trait_refs":[]})
}
fn parameters(variance: &str) -> Value {
    json!({"regions":[],"types":[{"index":0,"name":"T","variance":variance}],
        "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
fn vector(id: l::Id, inner: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(inner),"builtin":null}}})
}

impl Intrinsics {
    fn element_json<'source>(&self, ty: &'source l::Type) -> Result<Option<&'source Value>> {
        let l::Type::Adt(adt) = ty else {
            return Ok(None);
        };
        if Some(adt.id) != self.vector {
            return Ok(None);
        }
        let Some([element]) = adt.generics.get("types").map(Vec::as_slice) else {
            return Err("Vec requires one exact element type".into());
        };
        if adt.builtin.is_some()
            || adt.generics.len() != 4
            || !["regions", "const_generics", "trait_refs"]
                .iter()
                .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
        {
            return Err("unsupported Vec type arguments".into());
        }
        Ok(Some(element))
    }

    pub(crate) fn element(&self, ty: &l::Type) -> Result<Option<l::Untagged<l::Type>>> {
        let Some(element) = self.element_json(ty)? else {
            return Ok(None);
        };
        let ty: l::Untagged<l::Type> =
            serde_json::from_value(element.clone()).map_err(|_| "malformed Vec element type")?;
        if self.element_json(ty.get())?.is_some() {
            return Err("nested Vec element types are refused".into());
        }
        Ok(Some(ty))
    }

    pub(crate) fn type_metadata(source: &l::Source) -> Result<Self> {
        let mut vector_intrinsics = Self::default();
        for declaration in source.translated.type_decls.iter().flatten() {
            let [package, module, ty] = declaration.item_meta.name.as_slice() else {
                continue;
            };
            if !declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && package.ident() == Some("alloc")
                && module.ident() == Some("vec")
                && ty.ident() == Some("Vec")
                && declaration.kind == "Opaque"
                && serde_json::to_value(&declaration.generics).ok() == Some(parameters("Covariant"))
                && vector_intrinsics
                    .vector
                    .replace(declaration.def_id)
                    .is_some()
            {
                return Err("duplicate foreign Vec declaration".into());
            }
        }
        Ok(vector_intrinsics)
    }

    pub(crate) fn identify(source: &l::Source) -> Result<Self> {
        let mut vector_intrinsics = Self::type_metadata(source)?;
        let Some(id) = vector_intrinsics.vector else {
            return Ok(vector_intrinsics);
        };
        vector_intrinsics.panic_in_cleanup = length::panic_in_cleanup(source)?;
        vector_intrinsics.global_allocator = drop_glue::global_allocator(source)?;
        vector_intrinsics.drop_glue = drop_glue::identify(source, id);
        let destruct = push_intrinsic::destruct_id(source);
        vector_intrinsics.indices = index::identify(source, id);
        for declaration in source.translated.fun_decls.iter().flatten() {
            if push_intrinsic::candidate(declaration) {
                vector_intrinsics
                    .pushes
                    .entry(declaration.def_id)
                    .and_modify(|entry| *entry = Err("duplicate Vec::push declaration".into()))
                    .or_insert_with(|| {
                        push_intrinsic::check_declaration(id, destruct, declaration)
                    });
            }
            if length::candidate(declaration) {
                vector_intrinsics.lengths.insert(
                    declaration.def_id,
                    length::check_declaration(id, declaration),
                );
            }
            if declaration.item_meta.diagnostic_item == "vec_new" {
                vector_intrinsics
                    .constructors
                    .insert(declaration.def_id, check_new(id, declaration));
            }
        }
        Ok(vector_intrinsics)
    }

    pub(crate) fn validate_new_call(
        &self,
        call: &l::CallStatement,
        elidable_cleanup: bool,
    ) -> Result<bool> {
        if !self.matches_new_call(call)? {
            return Ok(false);
        }
        if !elidable_cleanup {
            super::cleanup_free_call(call)?;
        }
        Ok(true)
    }

    pub(crate) fn matches_new_call(&self, call: &l::CallStatement) -> Result<bool> {
        let l::Function::Regular(function) = &call.call.func;
        let l::FunctionKind::Fun(id) = function.kind;
        let Some(declaration) = self.constructors.get(&id) else {
            return Ok(false);
        };
        declaration.clone()?;
        let types = function.generics.get("types").map(Vec::as_slice);
        if !matches!(types, Some([actual]) if self.element_json(call.dest.ty.get())? == Some(actual))
            || function.generics.len() != 4
            || !["regions", "const_generics", "trait_refs"]
                .iter()
                .all(|key| function.generics.get(*key).is_some_and(Vec::is_empty))
            || !call.call.args.is_empty()
            || call.call.safety != "Inherit"
        {
            return Err("Vec::new call metadata mismatch".into());
        }
        Ok(true)
    }
}

fn check_new(id: l::Id, declaration: &l::Declaration) -> Result<()> {
    let ty = vector(id, json!({"Untagged":{"TypeVar":{"Free":0}}}));
    let bound = vector(id, json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}}));
    let generics = parameters("Unknown");
    let name = &declaration.item_meta.name;
    let [package, module, l::PathPart::Other(implementation), method] = name.as_slice() else {
        return Err("Vec::new requires the alloc Vec inherent method".into());
    };
    if declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || package.ident() != Some("alloc")
        || module.ident() != Some("vec")
        || method.ident() != Some("new")
        || declaration.body != "Opaque"
        || *implementation
            != json!({"Impl":{"Ty":{
                "params":generics,"skip_binder":bound,"kind":"InherentImplBlock"
            }}})
        || declaration.src != json!({"InherentImpl":{"self_ty":ty}})
        || declaration.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[],"output":ty})
        || serde_json::to_value(&declaration.generics).ok() != Some(generics)
    {
        return Err("Vec::new declaration signature or identity mismatch".into());
    }
    Ok(())
}
