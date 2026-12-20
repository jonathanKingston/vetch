//! Split an ordered, source-bound selection by its original positions.
//! A scalar may never consume a receiver slot or use its public alias.
use super::{BoundarySpec, Manifest, payloads::result_roots, word_vectors::public_root};
use crate::{aeneas_core::offset, llbc};
use core_ir::{Boundary, CompilationUnit, Export, Function, FunctionId, PointerWidth};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Offsets {
    unit: CompilationUnit,
    names: Vec<String>,
}

impl Offsets {
    pub(super) fn split(
        source: &llbc::Source,
        manifest: &mut Manifest,
        mut offsets: BTreeMap<usize, Function>,
    ) -> Result<Option<Self>, String> {
        const INVALID: &str =
            "expected unique ordered public roots and independent checked offsets";
        if offsets.is_empty() {
            return Ok(None);
        }
        if !matches!(manifest.boundary, BoundarySpec::Scalars)
            || manifest.roots.len() != manifest.exports.len()
            || manifest.roots.len() <= offsets.len()
        {
            return Err(INVALID.into());
        }
        let original = result_roots(&manifest.roots)?;
        let mut scalar_bodies = Vec::new();
        let mut scalar_exports = Vec::new();
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        let roots = std::mem::take(&mut manifest.roots);
        let exports = std::mem::take(&mut manifest.exports);
        for (position, (root, mut export)) in roots.into_iter().zip(exports).enumerate() {
            backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
            if export.function != position
                || !backend_js::is_binding_name(&export.name)
                || !seen.insert(export.name.clone())
            {
                return Err(INVALID.into());
            }
            names.push(export.name.clone());
            if let Some(body) = offsets.remove(&position) {
                let rust = public_root(source, &original[position])?;
                offset::authenticate(source, rust, &body)?;
                scalar_exports.push(Export {
                    name: export.name,
                    function: FunctionId(scalar_bodies.len()),
                });
                scalar_bodies.push(body);
            } else {
                export.function = manifest.roots.len();
                manifest.roots.push(root);
                manifest.exports.push(export);
            }
        }
        if !offsets.is_empty() {
            return Err(INVALID.into());
        }
        let unit = CompilationUnit::validate(
            scalar_bodies,
            scalar_exports,
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
        )
        .map_err(|e| e.to_string())?;
        Ok(Some(Self { unit, names }))
    }

    pub(super) fn finish(
        &self,
        module: backend_js::ClosedModule,
        mut declarations: String,
    ) -> Result<(String, String), String> {
        let output = module
            .with_unit(&self.unit)
            .and_then(|m| m.finish(&self.names))
            .map_err(|e| e.to_string())?;
        declarations.push_str(&crate::declarations::emit(&self.unit)?);
        Ok((output.source().to_owned(), declarations))
    }
}
