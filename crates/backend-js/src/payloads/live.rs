//! A closed set of operations on opaque, private WireRecord identities.
//! The frontend witnesses the source place and downcast. The target checks
//! nominal signatures again and derives every property key from the layout.
use super::*;
use core_ir::{FunctionId, HostCapability};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Observation {
    Recheck(RecordId),
    Tag(RecordId),
    Field {
        parent: RecordId,
        variant: Option<usize>,
        index: usize,
    },
    Group(RecordId),
}

pub fn borrowed(ty: Type) -> Type {
    match ty {
        Type::Record(id) => Type::WireRecord(id),
        _ => ty,
    }
}

fn payload(slots: &RecordLayout, k: usize) -> Result<RecordId> {
    match slots.fields.get(k).map(|f| f.ty) {
        Some(Type::Option(OptionPayload::Record(id))) => Ok(id),
        _ => Err(REFUSE),
    }
}

fn member<'a>(
    records: &'a [RecordLayout],
    sums: &BTreeMap<RecordId, Sum>,
    parent: RecordId,
    variant: Option<usize>,
    index: usize,
) -> Result<&'a core_ir::RecordField> {
    let id = match (sums.get(&parent), variant) {
        (Some(Sum::Tagged), Some(k)) => payload(records.get(parent.0).ok_or(REFUSE)?, k)?,
        (None, None) => parent,
        _ => return Err(REFUSE),
    };
    if sums.contains_key(&id) {
        return Err(REFUSE);
    }
    records
        .get(id.0)
        .and_then(|record| record.fields.get(index))
        .ok_or(REFUSE)
}

impl Observation {
    /// Both producer and consumer use this exact signature. No host import
    /// or user-selected property name is accepted.
    pub fn contract(
        self,
        ordinal: usize,
        records: &[RecordLayout],
        sums: &BTreeMap<RecordId, Sum>,
    ) -> Result<HostCapability> {
        let view = |ty| match ty {
            Type::Bool | Type::UInt(UInt::U32) | Type::I32 | Type::F64 => Ok(ty),
            Type::Record(id) if id.0 < records.len() && sums.get(&id) != Some(&Sum::Result) => {
                Ok(borrowed(ty))
            }
            _ => Err(REFUSE),
        };
        let (parameters, result) = match self {
            Self::Recheck(id) if sums.get(&id) == Some(&Sum::Tagged) && id.0 < records.len() => {
                (vec![Type::WireRecord(id)], Type::WireRecord(id))
            }
            Self::Tag(id) if sums.get(&id) == Some(&Sum::Tagged) && id.0 < records.len() => {
                (vec![Type::WireRecord(id)], Type::UInt(UInt::U32))
            }
            Self::Field {
                parent,
                variant,
                index,
            } => (
                vec![Type::WireRecord(parent)],
                view(member(records, sums, parent, variant, index)?.ty)?,
            ),
            Self::Group(id) if !sums.contains_key(&id) => {
                let fields = &records.get(id.0).ok_or(REFUSE)?.fields;
                let args = fields
                    .iter()
                    .map(|field| view(field.ty))
                    .collect::<Result<Vec<_>>>()?;
                (args, Type::WireRecord(id))
            }
            _ => return Err(REFUSE),
        };
        // Distinguish even two fields with identical receiver and result
        // types. Reordering or replacing a role must invalidate the plan.
        let role = match self {
            Self::Recheck(id) => format!("recheck_{}", id.0),
            Self::Tag(id) => format!("tag_{}", id.0),
            Self::Group(id) => format!("group_{}", id.0),
            Self::Field {
                parent,
                variant: None,
                index,
            } => format!("field_{}_{index}", parent.0),
            Self::Field {
                parent,
                variant: Some(k),
                index,
            } => format!("arm_{}_{k}_{index}", parent.0),
        };
        Ok(HostCapability {
            name: format!("payload_view_{ordinal}_{role}"),
            parameters,
            result,
        })
    }
}

/// A public owned signature remains the ABI witness. The selected private
/// implementation receives the corresponding guarded identities.
pub struct Views<'a> {
    pub roots: &'a BTreeMap<usize, FunctionId>,
    /// Public owned parameter moves. These use the ordinary Core function
    /// and never acquire a private WireRecord representation.
    pub transfers: &'a BTreeSet<usize>,
    pub operations: &'a [Observation],
}

impl Views<'_> {
    // Keep the owned signatures as validation witnesses without publishing
    // their inactive kernels. Ordinary callers can still reach an owned
    // version of a helper that also has a borrowed specialization.
    pub(super) fn reachable(&self, unit: &CompilationUnit) -> BTreeSet<usize> {
        let mut pending: Vec<_> = unit
            .exports()
            .iter()
            .map(|e| {
                self.roots
                    .get(&e.function.0)
                    .copied()
                    .unwrap_or(e.function)
                    .0
            })
            .collect();
        let mut seen = BTreeSet::new();
        while let Some(i) = pending.pop() {
            if seen.insert(i) {
                for block in &unit.functions()[i].ir().blocks {
                    for inst in &block.instructions {
                        if let Operation::Call { function, .. } = inst.operation {
                            pending.push(function.0);
                        }
                    }
                }
            }
        }
        seen
    }
}

pub(super) fn object(input: &Symbol) -> Stmt {
    check(Expr::logical_and(
        Expr::logical_and(
            Expr::typeof_is(Expr::local(input), Typeof::Object),
            Expr::logical_not(Expr::is_null(input)),
        ),
        Expr::logical_not(Expr::is_array(Expr::local(input))),
    ))
}

impl Codecs<'_> {
    fn guard_fields(
        &self,
        m: &mut ModuleBuilder,
        body: &mut Vec<Stmt>,
        input: &Symbol,
        layout: RecordId,
        tagged: bool,
    ) -> Result<()> {
        if self.sums.contains_key(&layout) {
            return Err(REFUSE);
        }
        let fields = &self.unit.records().get(layout.0).ok_or(REFUSE)?.fields;
        for field in fields {
            let key = m.admit_schema_field(&field.name);
            body.push(check(Expr::schema_path_has_own(input, &[], &key)));
            // The original integer guard reads separately for integer,
            // lower bound and upper bound. Each result must be a full u32.
            let count = if field.ty == Type::UInt(UInt::U32) {
                3
            } else {
                1
            };
            for _ in 0..count {
                let local = m.symbol("observed")?;
                body.push(Stmt::constant(&local, Expr::schema_field_read(input, &key)));
                self.input(m, body, field.ty, &local, false)?;
            }
        }
        exact_size(m, input, fields.len() + usize::from(tagged), body)
    }

    /// Use a path predicate rather than decoding a child once. A property
    /// can change between the type check, each bound and the actual body.
    /// Nominal products permit extra keys. Tagged codecs retain exact_size.
    pub(super) fn guard_product(
        &self,
        m: &mut ModuleBuilder,
        id: RecordId,
        word: &js_tooling::SchemaType,
    ) -> Result<Stmt> {
        use js_tooling::{RecordSchema, SchemaType};
        fn schema(
            m: &mut ModuleBuilder,
            layouts: &[RecordLayout],
            id: RecordId,
            word: &SchemaType,
            remaining: &mut usize,
        ) -> Result<RecordSchema> {
            let fields = &layouts.get(id.0).ok_or(REFUSE)?.fields;
            // Bound expansion across repeated child layouts as well as depth.
            *remaining = remaining.checked_sub(1 + fields.len()).ok_or(REFUSE)?;
            let mut checked = vec![];
            for f in fields {
                let ty = match f.ty {
                    Type::Bool => SchemaType::Bool,
                    Type::I32 => SchemaType::I32,
                    Type::F64 => SchemaType::F64,
                    Type::UInt(UInt::U32) => word.clone(),
                    Type::Record(child) => {
                        SchemaType::Record(schema(m, layouts, child, word, remaining)?)
                    }
                    _ => return Err(REFUSE),
                };
                checked.push((m.admit_schema_field(&f.name), ty));
            }
            Ok(RecordSchema::new(checked)?)
        }
        let input = m.symbol("product")?;
        let guard = schema(m, self.unit.records(), id, word, &mut 256)?;
        Ok(Stmt::function(
            &self.inputs[id.0],
            vec![input.clone()],
            vec![
                check(guard.predicate(&input)),
                Stmt::return_(Expr::local(&input)),
            ],
        ))
    }

    pub(super) fn guard_view(&self, m: &mut ModuleBuilder, id: RecordId) -> Result<Stmt> {
        let input = m.symbol("input")?;
        let mut body = vec![object(&input)];
        match self.sums.get(&id) {
            Some(Sum::Tagged) => {
                let tag = read(m, &input, "$tag", &mut body)?;
                let slots = &self.unit.records()[id.0];
                for (k, slot) in slots.fields.iter().enumerate() {
                    let mut branch = vec![];
                    self.guard_fields(m, &mut branch, &input, payload(slots, k)?, true)?;
                    branch.push(Stmt::return_(Expr::local(&input)));
                    body.push(Stmt::if_else(
                        equal(Expr::local(&tag), Expr::string(&slot.name)),
                        branch,
                        vec![],
                    ));
                }
                body.push(check(Expr::boolean(false)));
            }
            None => {
                self.guard_fields(m, &mut body, &input, id, false)?;
                body.push(Stmt::return_(Expr::local(&input)));
            }
            Some(Sum::Result) => return Err(REFUSE),
        }
        Ok(Stmt::function(&self.inputs[id.0], vec![input], body))
    }

    fn observer(&self, m: &mut ModuleBuilder, name: &Symbol, op: Observation) -> Result<Stmt> {
        let records = self.unit.records();
        if let Observation::Group(id) = op {
            let mut params = vec![];
            let mut fields = vec![];
            for field in &records[id.0].fields {
                let p = m.symbol("member")?;
                fields.push((field.name.clone(), Expr::local(&p)));
                params.push(p);
            }
            return Ok(Stmt::function(
                name,
                params,
                vec![Stmt::return_(Expr::object(fields)?)],
            ));
        }
        let input = m.symbol("receiver")?;
        let value = m.symbol("observed")?;
        let mut body = vec![];
        match op {
            Observation::Recheck(id) => {
                body.push(Stmt::return_(Expr::call(
                    Expr::local(&self.inputs[id.0]),
                    vec![Expr::local(&input)],
                )));
            }
            Observation::Tag(id) => {
                let key = m.admit_schema_field("$tag");
                body.push(Stmt::constant(
                    &value,
                    Expr::schema_field_read(&input, &key),
                ));
                for (k, field) in records[id.0].fields.iter().enumerate() {
                    body.push(Stmt::if_else(
                        equal(Expr::local(&value), Expr::string(&field.name)),
                        vec![Stmt::return_(Expr::number(k as u64)?)],
                        vec![],
                    ));
                }
                body.push(check(Expr::boolean(false)));
            }
            Observation::Field {
                parent,
                variant,
                index,
            } => {
                let field = member(records, self.sums, parent, variant, index)?;
                let key = m.admit_schema_field(&field.name);
                // A getter can replace a nested object after the entry guard.
                // Never let a prototype supply this Rust data property.
                if field.name == "__proto__" {
                    body.push(check(Expr::schema_path_has_own(&input, &[], &key)));
                }
                body.push(Stmt::constant(
                    &value,
                    Expr::schema_field_read(&input, &key),
                ));
                // Recursively revalidating a borrowed record here would add
                // observable getters. Check each used leaf at its actual read.
                match field.ty {
                    Type::Record(_) => body.push(object(&value)),
                    ty => {
                        self.input(m, &mut body, ty, &value, false)?;
                    }
                }
                body.push(Stmt::return_(Expr::local(&value)));
            }
            Observation::Group(_) => return Err(REFUSE),
        }
        Ok(Stmt::function(name, vec![input], body))
    }

    pub(super) fn bind_views(
        &self,
        views: &Views<'_>,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
        hosts: &mut host_imports::Targets,
        products: bool,
    ) -> Result<()> {
        let capabilities = self.unit.host_capabilities();
        if capabilities.len() != views.operations.len() {
            return Err(REFUSE);
        }
        let mut required = BTreeSet::new();
        let mut transfers = BTreeSet::new();
        for export in self.unit.exports() {
            let (params, result) = self.unit.signature(export.function).ok_or(REFUSE)?;
            if !params.iter().any(|t| matches!(t, Type::Record(_))) {
                continue;
            }
            if !products
                && params.iter().any(
                    |t| matches!(t, Type::Record(id) if self.sums.get(id) != Some(&Sum::Tagged)),
                )
            {
                return Err(REFUSE);
            }
            let index = export.function.0;
            if views.transfers.contains(&index) {
                let ir = self.unit.functions()[index].ir();
                let [block] = ir.blocks.as_slice() else {
                    return Err(REFUSE);
                };
                if !products
                    || params != [result]
                    || !block.instructions.is_empty()
                    || !matches!(block.parameters.as_slice(), [(id, ty)]
                        if *ty == result && matches!(block.terminator, Terminator::Return(v) if v == *id))
                {
                    return Err(REFUSE);
                }
                transfers.insert(index);
                continue;
            }
            required.insert(index);
            let private = *views.roots.get(&export.function.0).ok_or(REFUSE)?;
            let (wire, out) = self.unit.signature(private).ok_or(REFUSE)?;
            if out != result
                || wire
                    .iter()
                    .copied()
                    .ne(params.iter().copied().map(borrowed))
            {
                return Err(REFUSE);
            }
        }
        if transfers != *views.transfers || required.into_iter().ne(views.roots.keys().copied()) {
            return Err(REFUSE);
        }
        hosts.wire = !views.roots.is_empty();
        for (i, &op) in views.operations.iter().enumerate() {
            if capabilities[i] != op.contract(i, self.unit.records(), self.sums)? {
                return Err(REFUSE);
            }
            let name = m.symbol("observe")?;
            decls.push(self.observer(m, &name, op)?);
            hosts
                .entries
                .insert(i, host_imports::Target::LivePayload(name));
        }
        Ok(())
    }
}
