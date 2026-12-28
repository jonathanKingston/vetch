//! Assemble independently closed, unhosted units in one restricted AST.
//! A section can only refer to symbols allocated by its own lowering. The
//! allocator moves forward, but no earlier local is passed to another section.
use super::*;
use core_ir::{Boundary, CompilationUnit, PointerWidth};

pub(super) struct Section {
    pub(super) builder: ModuleBuilder,
    pub(super) body: Vec<Stmt>,
    pub(super) exports: Vec<(String, Symbol)>,
}

impl Section {
    pub(super) fn finish(self) -> Result<GeneratedModule, LoweringError> {
        Ok(self.builder.finish(self.body, self.exports)?)
    }
}

/// One target width and one symbol allocator. No source fragments, imports
/// or raw builder handles cross this API. A failed insertion consumes the
/// draft, so an earlier subset cannot be published after a failed check.
pub struct ClosedModule {
    profile: PointerWidth,
    section: Section,
}

impl ClosedModule {
    pub fn new(profile: PointerWidth) -> Self {
        Self {
            profile,
            section: Section {
                builder: ModuleBuilder::new(),
                body: vec![],
                exports: vec![],
            },
        }
    }

    fn append(
        self,
        profile: PointerWidth,
        build: impl FnOnce(ModuleBuilder) -> Result<Section, LoweringError>,
    ) -> Result<Self, LoweringError> {
        if self.profile != profile {
            return Err(LoweringError::UnsupportedSignature);
        }
        let Section {
            builder,
            mut body,
            mut exports,
        } = self.section;
        let next = build(builder)?;
        body.extend(next.body);
        exports.extend(next.exports);
        Ok(Self {
            profile,
            section: Section {
                builder: next.builder,
                body,
                exports,
            },
        })
    }

    pub fn with_unit(self, unit: &CompilationUnit) -> Result<Self, LoweringError> {
        if !unit.host_capabilities().is_empty() || unit.external_abi().is_some() {
            return Err(LoweringError::UnsupportedSignature);
        }
        let reads = match unit.boundary() {
            Boundary::CheckedRustScalars | Boundary::CheckedRustText => ByteReads::CheckEveryRead,
            Boundary::CheckedRustStrings | Boundary::CheckedRustOptions => ByteReads::ReuseGuard,
        };
        self.append(unit.profile(), |m| {
            unit_section(
                Some(m),
                unit,
                host_imports::PrimitiveImports::CheckText(&[]),
                &[],
                None,
                None,
                SectionPolicy::Standard(reads),
            )
        })
    }

    /// Only the existing live product entry authorizes by-value transfers.
    pub fn with_products(
        self,
        unit: &CompilationUnit,
        views: payloads::live::Views<'_>,
    ) -> Result<Self, LoweringError> {
        if views.roots.is_empty() && views.transfers.is_empty() {
            return Err(LoweringError::UnsupportedSignature);
        }
        self.append(unit.profile(), |m| {
            payloads::section(m, unit, &BTreeMap::new(), Some(views), true)
        })
    }

    pub fn with_payloads(
        self,
        unit: &CompilationUnit,
        sums: &BTreeMap<core_ir::RecordId, payloads::Sum>,
        views: payloads::live::Views<'_>,
    ) -> Result<Self, LoweringError> {
        self.append(unit.profile(), |m| {
            payloads::section(m, unit, sums, Some(views), false)
        })
    }

    /// A checked external ABI can grant local mutation effects only. Use
    /// the same root and capability authorization as the direct lowering.
    pub fn with_external(
        self,
        unit: &CompilationUnit,
        targets: CheckedExternalTargets<'_>,
    ) -> Result<Self, LoweringError> {
        if unit.host_capabilities().len() != targets.effects.len() {
            return Err(LoweringError::InvalidExternalTargets);
        }
        self.append(unit.profile(), |m| {
            unit_section(
                Some(m),
                unit,
                host_imports::PrimitiveImports::Trusted(&[]),
                &[],
                Some(CheckedWireTargets {
                    imports: &[],
                    fields: &[],
                }),
                Some(targets),
                SectionPolicy::Standard(ByteReads::ReuseGuard),
            )
        })
    }

    /// One module-private WeakMap spans all selected map roots.
    pub fn with_text_maps(
        self,
        entries: &[core_ir::text_maps::Entry],
    ) -> Result<Self, LoweringError> {
        let first = entries.first().ok_or(LoweringError::UnsupportedSignature)?;
        self.append(first.core().profile(), |m| text_maps::section(m, entries))
    }

    pub fn with_vectors(
        self,
        entries: &[core_ir::word_vectors::Entry],
    ) -> Result<Self, LoweringError> {
        let first = entries.first().ok_or(LoweringError::UnsupportedSignature)?;
        self.append(first.core().profile(), |m| {
            word_vectors::section(m, entries)
        })
    }

    pub fn with_results(
        self,
        entries: &[core_ir::result_inputs::Entry],
    ) -> Result<Self, LoweringError> {
        let first = entries.first().ok_or(LoweringError::UnsupportedSignature)?;
        self.append(first.core().profile(), |m| {
            payloads::result_inputs::section(m, entries)
        })
    }

    pub fn with_text_results(
        self,
        entries: &[core_ir::result_packing::TextEntry],
    ) -> Result<Self, LoweringError> {
        let first = entries.first().ok_or(LoweringError::UnsupportedSignature)?;
        self.append(first.core().profile(), |m| {
            payloads::result_inputs::text_section(m, entries)
        })
    }

    pub fn with_record_options(
        self,
        checked: &core_ir::record_options::Checked<'_>,
    ) -> Result<Self, LoweringError> {
        self.append(checked.unit().profile(), |m| {
            record_options::section(m, checked)
        })
    }

    /// Restore source selection order and require an exact bijection.
    pub fn finish(self, names: &[String]) -> Result<GeneratedModule, LoweringError> {
        let Section {
            builder,
            body,
            exports,
        } = self.section;
        if names.is_empty() || names.len() != exports.len() {
            return Err(LoweringError::UnsupportedSignature);
        }
        let mut available: BTreeMap<_, _> = exports.into_iter().collect();
        let mut ordered = Vec::with_capacity(names.len());
        for name in names {
            let symbol = available
                .remove(name)
                .ok_or(LoweringError::UnsupportedSignature)?;
            ordered.push((name.clone(), symbol));
        }
        Ok(builder.finish(body, ordered)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use PointerWidth::{Bits32, Bits64};
    use core_ir::word_vectors::{Action, Entry};

    fn row(name: &str, width: PointerWidth) -> Entry {
        Entry::new(name.into(), Action::Read(0), width).unwrap()
    }

    #[test]
    fn shared_allocator_and_ordered_exports() {
        let make = || {
            ClosedModule::new(Bits64)
                .with_vectors(&[row("right", Bits64)])
                .unwrap()
                .with_vectors(&[row("left", Bits64)])
                .unwrap()
                .finish(&["left".into(), "right".into()])
                .unwrap()
        };
        let assembled = make();
        let scopes = assembled.scopes();
        let names: std::collections::BTreeSet<_> =
            scopes.bindings.iter().map(|b| &b.name).collect();
        assert_eq!(names.len(), scopes.bindings.len());
        // Oxc reports the guarded operations' allowed JavaScript globals.
        assert_eq!(scopes.unresolved, ["Array", "Error", "Number", "TypeError"]);
        let source = assembled.source();
        assert_eq!(source, make().source());
        assert!(source.find(" as left").unwrap() < source.find(" as right").unwrap());
    }

    #[test]
    fn no_partial_or_ambiguous_artifact() {
        let left = || {
            ClosedModule::new(Bits64)
                .with_vectors(&[row("left", Bits64)])
                .unwrap()
        };
        assert!(left().with_vectors(&[row("right", Bits32)]).is_err());
        assert!(left().with_vectors(&[]).is_err());
        assert!(left().finish(&[]).is_err());
        assert!(left().finish(&["wrong".into()]).is_err());
        assert!(
            left()
                .with_vectors(&[row("right", Bits64)])
                .unwrap()
                .finish(&["left".into()])
                .is_err()
        );
        assert!(
            left()
                .with_vectors(&[row("left", Bits64)])
                .unwrap()
                .finish(&["left".into(), "left".into()])
                .is_err()
        );
        assert!(
            left()
                .with_vectors(&[row("right", Bits64)])
                .unwrap()
                .finish(&["right".into(), "right".into()])
                .is_err()
        );
    }
}
