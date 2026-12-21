//! Reconcile the private discriminants used by a closed Aeneas module with
//! the original repr(u32) declarations. The public ports remain scalar.
//! This selects a proof obligation. It never supplies a function body.
use super::{Result, llbc};
use std::collections::BTreeMap;

type Tags = BTreeMap<String, Vec<u32>>;

pub(super) struct Observations {
    tags: Tags,
    results: bool,
}

impl Observations {
    pub(super) fn select(source: &llbc::Source) -> Result<Option<Self>> {
        let mut tags = Tags::new();
        for (slot, entry) in source.translated.type_decls.iter().enumerate() {
            let Some(d) = entry else { continue };
            if !d.item_meta.is_local || d.kind.get("Enum").is_none() {
                continue;
            }
            use llbc::PathPart::Ident;
            let [Ident { ident: (owner, x) }, Ident { ident: (name, y) }] =
                d.item_meta.name.as_slice()
            else {
                return Err("expected a top-level private enum identity".into());
            };
            if owner != &source.translated.crate_name
                || x != 0
                || y != 0
                || !super::super::identifier(name)
            {
                return Err("invalid private enum owner".into());
            }
            let layout = source.checked_fieldless_tags(slot)?;
            if tags.insert(format!("AuditSource.{name}"), layout).is_some() {
                return Err("duplicate private enum identity".into());
            }
        }
        if tags.is_empty() {
            return Ok(None);
        }
        // Local trait bodies select the Result proof. The exporter must
        // independently verify every helper and every observer's control flow.
        let results = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_local && d.src.get("TraitImpl").is_some());
        Ok(Some(Self { tags, results }))
    }

    pub(super) fn policy(&self) -> &'static str {
        if self.results {
            "enum-results"
        } else {
            "enum-helpers"
        }
    }

    pub(super) fn check(&self, document: &[u8]) -> Result<()> {
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Layout {
            name: String,
            discriminants: Vec<u32>,
        }
        #[derive(serde::Deserialize)]
        struct Unit {
            enums: Vec<Layout>,
        }
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Results {
            aeneas_enum_results: Unit,
        }
        let unit: Unit = if self.results {
            serde_json::from_slice::<Results>(document)
                .map_err(|e| e.to_string())?
                .aeneas_enum_results
        } else {
            serde_json::from_slice(document).map_err(|e| e.to_string())?
        };
        let mut required = self.tags.clone();
        for layout in unit.enums {
            if required.remove(&layout.name) != Some(layout.discriminants) {
                return Err("functional enum identity or tags disagree with Charon".into());
            }
        }
        if !required.is_empty() {
            return Err("missing functional enum observation".into());
        }
        Ok(())
    }
}
