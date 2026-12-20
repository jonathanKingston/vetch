//! Core layouts from the rechecked Lean declaration and their ABI comparison.
use core_ir as c;
use serde::Deserialize;
use std::collections::{BTreeMap, VecDeque};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Document {
    pub(super) format: String,
    pub(super) root: String,
    pub(super) record: Shape,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Shape {
    Bool,
    U32,
    String,
    OptionalU32,
    Vector {
        element: Box<Self>,
    },
    Record {
        nominal: String,
        fields: Vec<Field>,
    },
    Enum {
        nominal: String,
        discriminants: Vec<u32>,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Field {
    pub(crate) name: String,
    #[serde(rename = "type")]
    pub(crate) kind: Shape,
}

#[derive(Default)]
pub(crate) struct Owned {
    pub(crate) records: Vec<c::RecordLayout>,
    pub(crate) enums: Vec<c::EnumLayout>,
    pub(super) record_ids: BTreeMap<String, c::RecordId>,
    pub(super) enum_ids: BTreeMap<String, c::EnumId>,
}

/// In a combined Aeneas module, this registry must come from the same
/// checked declarations as mount and the other selected Aeneas bodies.
pub struct LayoutTables<'a> {
    pub record_ids: &'a BTreeMap<String, c::RecordId>,
    pub enum_ids: &'a BTreeMap<String, c::EnumId>,
    pub records: &'a [c::RecordLayout],
    pub enums: &'a [c::EnumLayout],
}

impl Owned {
    pub(crate) fn new(root: &Shape) -> Result<Self, String> {
        Self::from_roots(&[root])
    }

    pub(crate) fn from_roots(roots: &[&Shape]) -> Result<Self, String> {
        let mut layouts = Self::default();
        let mut pending = VecDeque::new();
        for root in roots {
            let _ = layouts.intern(root, &mut pending)?;
        }
        // Number sibling declarations in source field order before expanding
        // their nested schemas. This is derived entirely from the Aeneas graph.
        while let Some((id, fields)) = pending.pop_front() {
            let fields = fields
                .iter()
                .map(|field| {
                    Ok(c::RecordField {
                        name: field.name.clone(),
                        ty: layouts.intern(&field.kind, &mut pending)?,
                    })
                })
                .collect::<Result<_, String>>()?;
            layouts.records[id.0].fields = fields;
        }
        Ok(layouts)
    }

    pub(crate) fn tables(&self) -> LayoutTables<'_> {
        LayoutTables {
            record_ids: &self.record_ids,
            enum_ids: &self.enum_ids,
            records: &self.records,
            enums: &self.enums,
        }
    }

    fn intern<'s>(
        &mut self,
        shape: &'s Shape,
        pending: &mut VecDeque<(c::RecordId, &'s [Field])>,
    ) -> Result<c::Type, String> {
        Ok(match shape {
            Shape::Bool => c::Type::Bool,
            Shape::U32 => c::Type::UInt(c::UInt::U32),
            Shape::String => c::Type::String,
            Shape::OptionalU32 => c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            Shape::Vector { element } => {
                let c::Type::Record(id) = self.intern(element, pending)? else {
                    return Err("Aeneas drain guard requires a nominal vector element".into());
                };
                c::Type::Vector(c::VectorElement::Record(id))
            }
            Shape::Record { nominal, fields } => {
                if let Some(&id) = self.record_ids.get(nominal) {
                    return Ok(c::Type::Record(id));
                }
                let id = c::RecordId(self.records.len());
                self.record_ids.insert(nominal.clone(), id);
                self.records.push(c::RecordLayout { fields: vec![] });
                pending.push_back((id, fields));
                c::Type::Record(id)
            }
            Shape::Enum {
                nominal,
                discriminants,
            } => {
                let id = *self.enum_ids.entry(nominal.clone()).or_insert_with(|| {
                    let id = c::EnumId(self.enums.len());
                    self.enums.push(c::EnumLayout {
                        discriminants: discriminants.clone(),
                    });
                    id
                });
                c::Type::Enum(id)
            }
        })
    }
}

pub(crate) struct Compare<'a> {
    pub(crate) records: &'a [c::RecordLayout],
    pub(crate) enums: &'a [c::EnumLayout],
    /// LLBC has independent nominal IDs. Compare its runtime guard shape;
    /// Aeneas IDs must additionally agree with the proven declaration names.
    pub(crate) nominal: Option<&'a LayoutTables<'a>>,
}

impl Shape {
    pub(crate) fn matches(&self, ty: c::Type, with: &Compare<'_>) -> bool {
        match (self, ty) {
            (Self::Bool, c::Type::Bool)
            | (Self::U32, c::Type::UInt(c::UInt::U32))
            | (Self::String, c::Type::String)
            | (Self::OptionalU32, c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))) => true,
            (Self::Vector { element }, c::Type::Vector(c::VectorElement::Record(id))) => {
                element.matches(c::Type::Record(id), with)
            }
            (Self::Record { nominal, fields }, c::Type::Record(id)) => {
                with.nominal
                    .is_none_or(|index| index.record_ids.get(nominal) == Some(&id))
                    && with.records.get(id.0).is_some_and(|record| {
                        fields.len() == record.fields.len()
                            && fields.iter().zip(&record.fields).all(|(source, actual)| {
                                source.name == actual.name && source.kind.matches(actual.ty, with)
                            })
                    })
            }
            (
                Self::Enum {
                    nominal,
                    discriminants,
                },
                c::Type::Enum(id),
            ) => {
                with.nominal
                    .is_none_or(|index| index.enum_ids.get(nominal) == Some(&id))
                    && with
                        .enums
                        .get(id.0)
                        .is_some_and(|schema| schema.discriminants == *discriminants)
            }
            _ => false,
        }
    }

    pub(super) fn drain_element(&self, vector: usize, raw: usize) -> Option<(&str, &str)> {
        let Self::Record {
            nominal: root,
            fields,
        } = self
        else {
            return None;
        };
        let Self::Vector { element } = &fields.get(vector)?.kind else {
            return None;
        };
        let Self::Record {
            nominal: entry,
            fields,
        } = element.as_ref()
        else {
            return None;
        };
        matches!(fields.get(raw)?.kind, Self::U32).then_some((root, entry))
    }
}
