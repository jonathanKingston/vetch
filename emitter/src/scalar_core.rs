//! Fail-closed scalar and by-value record LLBC → typed Core IR.
mod assertions;
pub(crate) mod byte_slices;
mod cfg;
mod cold_path;
pub(crate) mod const_items;
pub(crate) mod dispatch_prefix;
pub(crate) mod fieldless_enums;
pub(crate) mod fresh_host_records;
pub(crate) mod host_calls;
pub(crate) mod literal_panic;
pub(crate) mod longs;
mod moved_vectors;
pub(crate) mod numeric;
pub(crate) mod optional_drops;
pub(crate) mod optional_records;
pub(crate) mod ord_methods;
pub(crate) mod owned_text;
pub(crate) mod private_arrays;
pub(crate) mod promoted_str;
pub(crate) mod ranges;
pub(crate) mod readonly_host_leaf;
pub(crate) mod readonly_option;
pub(crate) mod render_header;
mod result_value;
pub(crate) mod slice_iterators;
pub(crate) mod storage;
pub(crate) mod sum_methods;
pub(crate) mod switch_plan;
pub(crate) mod text_calls;
pub(crate) mod vector_appends;
pub(crate) mod vectors;
pub(crate) mod wire_drop;
mod wire_lifetime;
pub(crate) mod wire_views;
pub(crate) mod word_methods;
mod words;
pub(crate) mod wrapping;
use crate::llbc as l;
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
type Env = BTreeMap<l::Id, (c::ValueId, c::Type)>;
const BLOCK_LIMIT: usize = 128;

/// Select a graph policy before lowering. The explicit scalar adapter
/// preserves its historical path expansion and refusal budget.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum JoinPolicy {
    #[default]
    Paths,
    CanonicalScalars,
    Compiler,
}

pub(crate) fn validate_storage_switch(switch: &l::Switch, ty: c::Type) -> Result<()> {
    switch_plan::validate(switch, ty).map(|_| ())
}

pub(crate) fn validate_bool_switch(switch: &l::Switch) -> Result<()> {
    switch_plan::validate(switch, c::Type::Bool).map(|_| ())
}

fn unit_adt(adt: &l::Adt) -> bool {
    adt.builtin.as_deref() == Some("Tuple") && adt.generics.values().all(Vec::is_empty)
}
pub(crate) fn ty(t: &l::Type) -> Result<c::Type> {
    match t {
        l::Type::Adt(adt) if unit_adt(adt) => Ok(c::Type::Unit),
        l::Type::Scalar(l::Scalar::Bool) => Ok(c::Type::Bool),
        l::Type::Scalar(l::Scalar::Float(w)) if w == "F64" => Ok(c::Type::F64),
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(w))) if w == "I32" => {
            Ok(c::Type::I32)
        }
        t if byte_slices::slice(t) => Ok(c::Type::ByteSlice),
        t if promoted_str::shared_ref(t) => Ok(c::Type::Str),
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) => {
            Ok(c::Type::UInt(unsigned(w)?))
        }
        _ => Err("scalar Core supports only u8/u32/usize/bool/unit".into()),
    }
}

fn unsigned(width: &str) -> Result<c::UInt> {
    match width {
        "U8" => Ok(c::UInt::U8),
        "U32" => Ok(c::UInt::U32),
        "U64" => Ok(c::UInt::U64),
        "Usize" => Ok(c::UInt::Usize),
        _ => Err("unsupported unsigned width".into()),
    }
}

pub(crate) fn wire_field_type(ty: c::Type) -> Option<c::Type> {
    match ty {
        c::Type::Vector(c::VectorElement::Record(element)) => Some(c::Type::WireVector(element)),
        c::Type::UInt(c::UInt::U32) | c::Type::Bool | c::Type::String => Some(ty),
        _ => None,
    }
}

#[derive(Default)]
pub(crate) struct RecordContext<'source> {
    pub joins: JoinPolicy,
    pub storage_plans: BTreeMap<l::Id, crate::llbc_storage_plan::FunctionPlan>,
    // None retains the legacy selected-kernel admission, not a public usize ABI.
    pub shared_profile: Option<c::PointerWidth>,
    pub checked_options: bool,
    pub returned_text_fields: bool,
    pub ids: BTreeMap<l::Id, c::RecordId>,
    pub layouts: Vec<c::RecordLayout>,
    pub word_source: Option<&'source l::Translated>,
    pub wrapping: wrapping::Methods,
    pub extractions: sum_methods::Methods,
    pub byte_intrinsics: byte_slices::Intrinsics,
    pub owned_text: owned_text::Intrinsics,
    pub split_pair: Option<c::RecordId>,
    pub pattern_source: Option<&'source l::Source>,
    pub hosted_text: BTreeMap<l::Id, owned_text::host_window::Contract>,
    pub readonly_field_text: BTreeMap<l::Id, owned_text::view::readonly_field::Contract<'source>>,
    pub literal_panic: literal_panic::Plan,
    pub vectors: vectors::Intrinsics,
    // Register only after the enclosing storage/ABI analysis establishes the
    // observation's private dense input and length premise.
    pub private_vec_observations:
        BTreeMap<l::Id, vectors::bounded_map::observations::Observations<'source>>,
    /// Exact private producer body -> (product, vector field, row).
    pub private_row_producers: BTreeMap<*const serde_json::Value, (l::Id, usize, l::Id)>,
    pub private_field_observations: BTreeMap<l::Id, vectors::private_observation::Witness<'source>>,
    pub conditional_vec_producers:
        BTreeMap<l::Id, vectors::bounded_map::observations::ConditionalObservation<'source>>,
    pub enums: fieldless_enums::Enums,
    pub option_declaration: Option<&'source l::TypeDeclaration>,
    pub result_declaration: Option<&'source l::TypeDeclaration>,
    pub result_drop_source: Option<&'source l::Source>,
    pub option_drops: optional_drops::Intrinsics,
    pub wire_scope: bool,
    /// Selected public guarded wire root returning an owned string.
    pub wire_writer: bool,
    /// Private shared parameter for the current owned traversal only.
    pub owned_traversal: Option<l::Id>,
    pub owned_reader: bool,
    pub wire_records: BTreeSet<l::Id>,
    pub wire_releases: wire_drop::Releases,
    pub storage_releases: wire_drop::Releases,
    pub wire_callees: BTreeMap<l::Id, Result<wire_views::Callee>>,
    pub text_callees: BTreeMap<l::Id, Result<text_calls::Callee>>,
    pub readonly_host_leaves: BTreeMap<l::Id, readonly_host_leaf::Leaf>,
    pub wire_fields: BTreeMap<(c::RecordId, usize), c::HostCapabilityId>,
    pub fresh_host_records: BTreeMap<l::Id, Vec<fresh_host_records::Witness>>,
    pub host_regions: BTreeMap<l::Id, usize>,
    pub host_signatures: BTreeMap<l::Id, host_calls::HostSignature>,
    pub promoted_globals: BTreeMap<l::Id, &'source l::GlobalDeclaration>,
    pub const_items: const_items::Cache,
}
impl RecordContext<'_> {
    pub(crate) fn text_fold(&self, body: &l::StructuredBody) -> bool {
        (self.owned_traversal.is_some() || self.wire_writer)
            && body
                .locals
                .locals
                .first()
                .is_some_and(|l| l.index == 0 && self.owned_text.is_string(l.ty.get()))
    }
    pub(crate) fn bounded_vector_producer(&self, id: l::Id) -> bool {
        self.private_vec_observations.contains_key(&id)
            || self.conditional_vec_producers.contains_key(&id)
    }

    pub(crate) fn private_vectors<'body>(
        &self,
        declaration: &l::Declaration,
        body: &'body l::StructuredBody,
    ) -> Result<vectors::bounded_map::observations::Bound<'body>> {
        if let Some(witness) = self.conditional_vec_producers.get(&declaration.def_id) {
            if self.wire_scope || self.shared_profile != Some(witness.pointer_width()) {
                return Err(
                    "conditional Vec producer requires the checked private pointer profile".into(),
                );
            }
            return witness.bind(body, &declaration.body);
        }
        if let Some(witness) = self.private_field_observations.get(&declaration.def_id) {
            if self.wire_scope {
                return Err("private Vec field observations refuse wire functions".into());
            }
            return witness.bind(body, &declaration.body);
        }
        if let Some(witness) = self.private_vec_observations.get(&declaration.def_id) {
            if self.wire_scope || self.shared_profile != Some(witness.pointer_width()) {
                return Err("private Vec observations require the checked pointer profile".into());
            }
            return witness.bind(body, &declaration.body);
        }
        Ok(Default::default())
    }

    pub fn adt(&self, adt: &l::Adt) -> Result<c::RecordId> {
        if let Some(record) = self.wrapping.record(adt) {
            return Ok(record);
        }
        if adt.builtin.is_some() || adt.generics.values().any(|v| !v.is_empty()) {
            return Err("record requires a nongeneric named type".into());
        }
        self.ids
            .get(&adt.id)
            .copied()
            .ok_or_else(|| "unknown LLBC record identity".into())
    }
    pub fn ty(&self, t: &l::Type) -> Result<c::Type> {
        if let Some(element) = self.vectors.element(t)? {
            let element = match self.ty(element.get())? {
                c::Type::Bool => c::VectorElement::Bool,
                c::Type::UInt(width) => c::VectorElement::UInt(width),
                c::Type::String => c::VectorElement::String,
                c::Type::Record(id) => c::VectorElement::Record(id),
                _ => return Err("unsupported Vec element type".into()),
            };
            return Ok(c::Type::Vector(element));
        }
        if self.owned_text.is_string(t) {
            return Ok(c::Type::String);
        }
        if let l::Type::Adt(adt) = t
            && !unit_adt(adt)
        {
            if self.is_optional(adt) {
                if let Some(general) = self.general_option(adt)? {
                    return Ok(c::Type::Option(general));
                }
                let record = self.optional_record(adt)?;
                let payload = self
                    .optional_payload(adt)?
                    .ok_or("missing Option payload")?;
                return Ok(if self.is_wire(payload.get()) {
                    c::Type::OptionalWireRecord(record)
                } else {
                    c::Type::OptionalRecord(record)
                });
            }
            if let Some(layout) = self.result_type(adt)? {
                return Ok(c::Type::Result(layout));
            }
            if let Some(layout) = self.enums.layout(adt)? {
                return Ok(c::Type::Enum(layout));
            }
            let record = self.adt(adt)?;
            return Ok(if self.is_wire(t) {
                c::Type::WireRecord(record)
            } else {
                c::Type::Record(record)
            });
        }
        if let l::Type::Ref(_, inner, access) = t
            && let l::Type::Adt(adt) = inner.get()
            && self.ids.contains_key(&adt.id)
        {
            if self.is_wire(inner.get()) {
                return match access {
                    l::Mutability::Shared => Ok(c::Type::WireRecord(self.adt(adt)?)),
                    l::Mutability::Mut => {
                        Err("checked wire records require shared references".into())
                    }
                };
            }
            if self.storage_plans.is_empty() {
                return Err("source references require checked storage plan".into());
            }
            return Ok(c::Type::RecordRef {
                record: self.adt(adt)?,
                access: match access {
                    l::Mutability::Shared => c::RecordAccess::ReadOnly,
                    l::Mutability::Mut => c::RecordAccess::ReadWrite,
                },
            });
        }
        let ty = ty(t)?;
        if self.shared_profile.is_none()
            && matches!(
                ty,
                c::Type::I32
                    | c::Type::F64
                    | c::Type::UInt(c::UInt::U8 | c::UInt::U64 | c::UInt::Usize)
                    | c::Type::ByteSlice
                    | c::Type::Str
            )
        {
            return Err("legacy scalar Core supports only u32/bool/unit".into());
        }
        Ok(ty)
    }
    fn constant(&self, value: &l::Constant) -> Result<c::Value> {
        let ty = self.ty(value.ty.get())?;
        match &value.kind {
            _ if ty == c::Type::F64 => numeric::float(value),
            _ if ty == c::Type::I32 => numeric::signed(value).map(c::Value::I32),
            l::ConstantKind::Bool(b) if ty == c::Type::Bool => Ok(c::Value::Bool(*b)),
            l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) => {
                let kind = unsigned(width)?;
                if ty != c::Type::UInt(kind)
                    || text.is_empty()
                    || !text.bytes().all(|c| c.is_ascii_digit())
                {
                    return Err("mistyped or malformed unsigned literal".into());
                }
                let value = text
                    .parse::<u64>()
                    .map_err(|_| "invalid unsigned literal")?;
                let max = match (kind, self.shared_profile) {
                    (c::UInt::U8, _) => u8::MAX.into(),
                    (c::UInt::U32, _) | (c::UInt::Usize, Some(c::PointerWidth::Bits32)) => {
                        u32::MAX.into()
                    }
                    (c::UInt::U64, Some(_)) | (c::UInt::Usize, Some(c::PointerWidth::Bits64)) => {
                        u64::MAX
                    }
                    _ => return Err("usize requires an explicit shared profile".into()),
                };
                if value > max {
                    return Err("unsigned literal exceeds source width".into());
                }
                Ok(c::Value::UInt { ty: kind, value })
            }
            _ => Err("scalar Core refuses constant".into()),
        }
    }
}

// Cleanup-free scalar calls propagate the original panic. Do not discard
// observable unwind effects or treat an arbitrary cleanup body as a resume.
pub(crate) fn direct_call(call: &l::CallStatement, empty_cleanup: bool) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    if reference.generics.values().any(|v| !v.is_empty()) {
        return Err("scalar Core refuses generic calls".into());
    }
    if !empty_cleanup {
        cleanup_free_call(call)?;
    }
    let l::FunctionKind::Fun(id) = reference.kind;
    Ok(id)
}

pub(crate) fn selected_call(
    call: &l::CallStatement,
    records: &RecordContext<'_>,
    empty_cleanup: bool,
    storage: bool,
    body_regions: Option<u64>,
) -> Result<l::Id> {
    if let Some(id) = wire_views::call(call, records, empty_cleanup, body_regions)? {
        return Ok(id);
    }
    if let Some(id) = text_calls::call(call, records, empty_cleanup, body_regions)? {
        return Ok(id);
    }
    if storage {
        storage::discover_call(call, empty_cleanup)
    } else {
        direct_call(call, empty_cleanup)
    }
}

pub(crate) fn cleanup_free_call(call: &l::CallStatement) -> Result<()> {
    let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
        return Err("scalar call requires explicit unwind resume".into());
    };
    if !matches!(last.kind, l::StatementKind::UnwindResume)
        || prefix
            .iter()
            .any(|s| !matches!(s.kind, l::StatementKind::StorageDead(_)))
    {
        return Err("scalar Core refuses call unwind effects".into());
    }
    Ok(())
}

pub fn lower(decl: &l::Declaration) -> Result<c::ValidatedFunction> {
    lower_raw(decl, &BTreeMap::new(), &RecordContext::default())?
        .validate(c::PointerWidth::Bits64)
        .map_err(|e| format!("Core validation: {e}"))
}

/// Source signatures come from the same declarations as the closed raw unit.
/// No independently validated Core handle or caller-asserted result type is used.
pub(crate) struct CallSignature {
    pub function: c::FunctionId,
    pub parameters: Vec<c::Type>,
    pub result: c::Type,
}

pub(crate) fn local_place_occurrences(v: &serde_json::Value, id: l::Id) -> usize {
    match v {
        serde_json::Value::Object(o) => {
            usize::from(o.len() == 1 && o.get("Local") == Some(&serde_json::json!(id)))
                + o.values()
                    .map(|v| local_place_occurrences(v, id))
                    .sum::<usize>()
        }
        serde_json::Value::Array(a) => a.iter().map(|v| local_place_occurrences(v, id)).sum(),
        _ => 0,
    }
}

pub(crate) fn parameter_types(
    signature: &l::Signature,
    storage: Option<&crate::llbc_storage_plan::FunctionPlan>,
    records: &RecordContext<'_>,
) -> Result<Vec<c::Type>> {
    signature
        .inputs
        .iter()
        .enumerate()
        .map(|(index, input)| {
            if storage.is_some_and(|plan| {
                matches!(
                    plan.parameters.get(index),
                    Some(crate::llbc_storage_plan::Shape::SharedOptionalU32(_))
                )
            }) {
                Ok(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
            } else {
                records.ty(input.get())
            }
        })
        .collect()
}

pub(crate) fn lower_raw(
    decl: &l::Declaration,
    calls: &BTreeMap<l::Id, CallSignature>,
    records: &RecordContext,
) -> Result<c::Function> {
    lower_with_arrays(decl, calls, records, None)
}

pub(crate) fn lower_with_arrays(
    decl: &l::Declaration,
    calls: &BTreeMap<l::Id, CallSignature>,
    records: &RecordContext,
    array_source: Option<&l::Source>,
) -> Result<c::Function> {
    let storage_plan = records.storage_plans.get(&decl.def_id);
    if records.wire_scope
        && let Some(wire_callee) = records.wire_callees.get(&decl.def_id)
    {
        wire_callee.as_ref().map_err(String::clone)?;
    } else if let Some(text_callee) = records.text_callees.get(&decl.def_id) {
        text_callee.as_ref().map_err(String::clone)?;
    } else if storage_plan.is_none() && records.shared_profile.is_some() {
        byte_slices::source_regions(decl)?;
    } else if storage_plan.is_none() && decl.generics.values().any(|v| !v.is_empty()) {
        return Err("scalar Core refuses generics".into());
    }
    let signature: l::Signature =
        serde_json::from_value(decl.signature.clone()).map_err(|e| e.to_string())?;
    if signature.is_variadic {
        return Err("scalar Core refuses variadic signatures".into());
    }
    let l::Body::Structured(body) =
        serde_json::from_value(decl.body.clone()).map_err(|e| e.to_string())?
    else {
        return Err("scalar Core requires structured body".into());
    };
    if records.checked_options {
        readonly_host_leaf::check_option_float_copies(
            records.pattern_source.ok_or("missing Option source")?,
            &decl.body,
        )?;
    }
    let arrays = if let Some(source) = array_source {
        if storage_plan.is_some() || records.shared_profile.is_none() {
            return Err("local array requires private scalar storage".into());
        }
        private_arrays::check(
            source,
            &records.byte_intrinsics,
            &body,
            &decl.body["Structured"],
        )?
    } else {
        Default::default()
    };
    let slice_plan = byte_slices::Plan::build(&body, &decl.body, &records.byte_intrinsics)?;
    let mut vector_appends = vector_appends::Sites::bind(&body, &decl.body, records, storage_plan)?;
    let option_captures =
        readonly_option::Captures::bind(&body, &decl.body, storage_plan, records)?;
    let fresh_sites = records
        .fresh_host_records
        .get(&decl.def_id)
        .map_or(&[][..], Vec::as_slice);
    let fresh_records = fresh_host_records::Bound::bind(&body.body, &decl.body, fresh_sites)?;
    let optional_parameters: BTreeSet<_> = storage_plan
        .into_iter()
        .flat_map(|plan| plan.parameters.iter().enumerate())
        .filter_map(|(index, shape)| {
            matches!(shape, crate::llbc_storage_plan::Shape::SharedOptionalU32(_))
                .then_some(index + 1)
        })
        .collect();
    let private_vectors = records.private_vectors(decl, &body)?;
    if (private_vectors.input.is_some() || private_vectors.owned_input.is_some())
        && storage_plan.is_none()
    {
        return Err("private Vec observations require planned private storage".into());
    }
    if let Some(site) = &private_vectors.append {
        vector_appends.bind_direct(site)?;
    }
    let vector_loans = vectors::length::Plan::build_with_private(
        &body,
        &decl.body,
        records,
        &vector_appends,
        private_vectors,
    )?;
    let mut option_drops = if vector_loans.private.append.is_some() {
        optional_drops::Plan::bounded_traversal(&vector_loans.private)
    } else {
        optional_drops::Plan::build(&body, &decl.body, records, storage_plan)?
    };
    if storage_plan.is_some_and(|plan| plan.readonly_frame)
        && let Some(observer) = optional_records::observer::check(&body, &decl.body, records)?
        && let Some(switch) = observer.ignored_payload
    {
        option_drops.bind_ignored_optional_payload(switch);
    }
    option_drops.bind_private_observations(&vector_loans.private);
    option_drops.bind_returned(&vector_appends);
    option_drops.bind_fresh_record(&fresh_records);
    let text_views = if let Some(loan) = vector_loans.private.text_loan {
        owned_text::view::Plan::bounded_traversal(loan)
    } else if let Some(contract) = records.hosted_text.get(&decl.def_id) {
        option_drops.bind_host_text(contract.verify_body(
            &body,
            &decl.body,
            records,
            &vector_loans.index,
        )?)
    } else if let Some(contract) = records.readonly_field_text.get(&decl.def_id) {
        if records.wire_scope {
            return Err("private String field cannot mix with wire storage".into());
        }
        contract.check_plan(&decl.body, storage_plan)?;
        owned_text::view::Plan::build_for_readonly_field(
            &body,
            &decl.body,
            records,
            &vector_loans.index,
            contract,
        )?
    } else {
        owned_text::view::Plan::with_strips(
            &body,
            &decl.body,
            records,
            &vector_loans.index,
            option_drops.strip_receivers(),
        )?
    };
    let mut locals = BTreeMap::new();
    for local in &body.locals.locals {
        if locals
            .insert(
                local.index,
                if let Some(&ty) = arrays.locals.get(&local.index) {
                    ty
                } else if let Some(ty) =
                    option_drops.patterns.ty(local.index, records.split_pair)?
                {
                    ty
                } else if optional_parameters.contains(&local.index) {
                    c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))
                } else if option_captures.needs_marker(local.index)
                    || vector_appends.is_loan_local(local.index)
                    || fresh_records.marker(local.index)
                {
                    c::Type::Unit // Source-only marker, never emitted as a value.
                } else if records.literal_panic.erased_local(local.index) {
                    // Only the witnessed constructor and terminal panic use it.
                    // Preserve local lifetime markers without admitting fmt values.
                    c::Type::Unit
                } else if slice_plan.locals.contains(&local.index) {
                    c::Type::UInt(c::UInt::U8)
                } else if text_views.loans.contains(&local.index) {
                    c::Type::String
                } else if vector_loans.locals.contains(&local.index) {
                    let l::Type::Ref(_, inner, l::Mutability::Shared) = local.ty.get() else {
                        return Err("planned Vec loan type mismatch".into());
                    };
                    vector_loans.local_type(local.index, inner.get(), records)?
                } else if vector_loans.private.element(local.index) {
                    let l::Type::Ref(_, referent, l::Mutability::Shared) = local.ty.get() else {
                        return Err(
                            "private Vec element local requires checked readonly type".into()
                        );
                    };
                    let ty = records.ty(referent.get())?;
                    if !matches!(ty, c::Type::Record(_)) {
                        return Err(
                            "private Vec element local requires a nominal record value".into()
                        );
                    }
                    ty
                } else if let Some(element) = vector_loans.index.element_type(local.index) {
                    let record = *records
                        .ids
                        .get(&element)
                        .ok_or("unknown checked wire element layout")?;
                    if records.owned_traversal.is_some() {
                        c::Type::Record(record)
                    } else {
                        c::Type::WireRecord(record)
                    }
                } else {
                    vector_appends.local_ty(records, local.index, local.ty.get())?
                },
            )
            .is_some()
        {
            return Err("duplicate LLBC local".into());
        }
    }
    option_drops.patterns.bind(&mut locals)?;
    if records.owned_traversal.is_some() {
        for (&id, ty) in &locals {
            if matches!(ty, c::Type::RecordRef { .. }) && id != 1 {
                return Err("owned traversal cannot introduce another record reference".into());
            }
        }
    }
    let inputs = parameter_types(&signature, storage_plan, records)?;
    let output = vector_appends.local_ty(records, 0, signature.output.get())?;
    if body.locals.arg_count != inputs.len() || locals.get(&0) != Some(&output) {
        return Err("LLBC scalar signature/locals mismatch".into());
    }
    if storage_plan.is_none()
        && locals
            .values()
            .any(|t| matches!(t, c::Type::RecordRef { .. }))
    {
        return Err("source references require a plan for this declaration".into());
    }
    if storage_plan.is_none() && fresh_sites.is_empty() && records.shared_profile.is_none() {
        scan(&body.body)?;
    } else {
        scan_with_sites(
            &body.body,
            records,
            &option_drops,
            storage_plan.is_some(),
            SourceSites {
                arrays: &arrays,
                appends: &vector_appends,
                option_captures: &option_captures,
                fresh_records: &fresh_records,
            },
            Some(&vector_loans.index),
        )?;
    }
    wire_lifetime::validate(&body, &decl.body, records)?;
    let moved_vectors = if let Some(owner) = vector_appends.returned_owner {
        moved_vectors::Plan::returned(owner)
    } else if vector_loans.private.append.is_some() {
        // The closed traversal checks its terminal and row moves by operand
        // identity. The straight-line fallback must not rediscover them.
        Default::default()
    } else {
        moved_vectors::Plan::build(&body, &decl.body, records, &option_drops)?
    };
    let mut lower = Lower {
        storage_plan,
        type_only: true,
        arrays,
        slice_plan,
        moved_vectors,
        vector_loans,
        vector_appends,
        option_captures,
        option_call_moves: BTreeMap::new(),
        option_source_locals: body
            .locals
            .locals
            .iter()
            .filter_map(|local| match local.ty.get() {
                l::Type::Adt(adt) if matches!(locals[&local.index], c::Type::OptionalRecord(_)) => {
                    Some((local.index, adt))
                }
                _ => None,
            })
            .collect(),
        fresh_records,
        optional_parameters,
        text_views,
        option_drops,
        locals,
        next: 0,
        blocks: vec![],
        calls,
        records,
        body_regions: decl.body["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0),
    };
    // Validate every original expression/place/call before CPS can discard a
    // suffix. Disposable typed values/instructions never initialize live source.
    lower.preflight(&body.body.statements)?;
    lower.next = 0;
    lower.type_only = false;
    let mut env = Env::new();
    let mut params = vec![];
    for (i, t) in inputs.iter().enumerate() {
        if lower.locals.get(&(i + 1)) != Some(t) {
            return Err("LLBC scalar parameter mismatch".into());
        }
        let v = lower.fresh();
        params.push((v, *t));
        env.insert(i + 1, (v, *t));
    }
    lower.blocks.push(None);
    let use_graph = cfg::contains_loop(&body.body)
        || match records.joins {
            JoinPolicy::Paths => false,
            JoinPolicy::Compiler => cfg::needs_joins(&body.body, records.joins),
            JoinPolicy::CanonicalScalars => {
                storage_plan.is_none()
                    && body.locals.locals.iter().all(|local| {
                        matches!(
                            ty(local.ty.get()),
                            Ok(c::Type::Bool | c::Type::UInt(c::UInt::U32))
                        )
                    })
                    && cfg::needs_joins(&body.body, records.joins)
            }
        };
    if use_graph {
        for local in &body.locals.locals {
            if let l::Type::Adt(adt) = local.ty.get()
                && records.enums.is_candidate(adt)
                && !records.enums.checked_copy_layout(adt)?
            {
                return Err("move-only fieldless enum in loop-bearing source is refused".into());
            }
        }
        cfg::lower(&mut lower, &body.body, env, params)?;
    } else {
        lower.path(body.body.statements.iter().collect(), env, params, 0)?;
    }
    let f = c::Function {
        parameters: inputs,
        result: output,
        blocks: lower
            .blocks
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("unfinished scalar blocks")?,
    };
    Ok(f)
}
struct Lower<'a> {
    body_regions: u64,
    storage_plan: Option<&'a crate::llbc_storage_plan::FunctionPlan>,
    type_only: bool,
    arrays: private_arrays::Plan<'a>,
    slice_plan: byte_slices::Plan,
    moved_vectors: moved_vectors::Plan,
    vector_loans: vectors::length::Plan<'a>,
    vector_appends: vector_appends::Sites<'a>,
    option_captures: readonly_option::Captures<'a>,
    option_call_moves: BTreeMap<*const l::CallStatement, optional_records::OwnershipMove>,
    option_source_locals: BTreeMap<l::Id, &'a l::Adt>,
    fresh_records: fresh_host_records::Bound<'a>,
    optional_parameters: BTreeSet<l::Id>,
    text_views: owned_text::view::Plan,
    option_drops: optional_drops::Plan,
    records: &'a RecordContext<'a>,
    calls: &'a BTreeMap<l::Id, CallSignature>,
    locals: BTreeMap<l::Id, c::Type>,
    next: usize,
    blocks: Vec<Option<c::Block>>,
}
struct DispatchState {
    index: usize,
    env: Env,
    parameters: Vec<(c::ValueId, c::Type)>,
    instructions: Vec<c::Instruction>,
    subject: c::ValueId,
}
impl Lower<'_> {
    fn preflight(&mut self, statements: &[l::Statement]) -> Result<()> {
        self.preflight_path(&statements.iter().collect::<Vec<_>>())
    }

    fn preflight_path(&mut self, statements: &[&l::Statement]) -> Result<()> {
        let mut environment: Env = self
            .locals
            .keys()
            .map(|&id| (id, (c::ValueId(id), self.local_value_type(id))))
            .collect();
        for (position, &statement) in statements.iter().enumerate() {
            if self.array_effect(statement, &mut environment, &mut vec![])? {
                continue;
            }
            match &statement.kind {
                l::StatementKind::Assign(..)
                    if self.vector_appends.is_reservation(statement)
                        || self.option_captures.erases(statement)
                        || self.fresh_records.assignment(statement) => {}
                l::StatementKind::Assign(place, value) => {
                    let mut discarded = vec![];
                    self.assign(
                        place,
                        value,
                        self.vector_loans.wire_member_move(statement),
                        &mut environment,
                        &mut discarded,
                    )?;
                }
                l::StatementKind::Borrowck(_) if self.option_captures.erases(statement) => {}
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                    if !self.storage_fake_read(place, &environment)? {
                        self.read_place(place, &environment, &mut vec![])?;
                    }
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    if !self.locals.contains_key(id) {
                        return Err("unknown storage local".into());
                    }
                }
                l::StatementKind::Call(call) if self.records.literal_panic.constructor(call) => {}
                l::StatementKind::Call(call) => {
                    let mut out = vec![];
                    if !self.vector_append_effect(call, &mut environment, &mut out)? {
                        let (value, result) = self.call(call, &environment, &mut out)?;
                        self.write_place(&call.dest, value, result, &mut environment, &mut out)?;
                    }
                }
                l::StatementKind::Drop { place, .. } => {
                    self.vacuous_drop(statement, place, &mut environment)?
                }
                l::StatementKind::Switch(switch) => {
                    if let Some(plan) = self.result_match(switch, &statements[position + 1..])? {
                        self.preflight_path(&plan.ok.statements)?;
                        self.preflight_path(&plan.err.statements)?;
                        if plan.ok.uses_suffix || plan.err.uses_suffix {
                            return Ok(());
                        }
                        continue;
                    }
                    if self.enum_dispatch_plan(switch)?.is_some() {
                        self.switch_subject(switch, &environment, &mut vec![])?;
                        for branch in &switch.branches {
                            self.preflight(&branch.statements)?;
                        }
                        continue;
                    }
                    let l::Scrutinee::Value(subject) = &switch.data.scrutinee else {
                        let plan = self.optional_match(switch)?;
                        self.preflight(&plan.none.statements)?;
                        self.preflight(plan.some)?;
                        continue;
                    };
                    let (_, ty) = self.operand(subject, &environment, &mut vec![])?;
                    switch_plan::validate(switch, ty)?;
                    for branch in &switch.branches {
                        self.preflight(&branch.statements)?;
                    }
                }
                l::StatementKind::Assert(site) => {
                    self.assertion_condition(site, &environment)?;
                }
                l::StatementKind::Panic(panic) => self.panic_inputs(panic, &environment)?,
                // Validate original loop bodies before CFG reachability filtering.
                l::StatementKind::Loop(body) => self.preflight(&body.statements)?,
                _ => {}
            }
        }
        Ok(())
    }
    fn private_enum_sites(
        &self,
        switch: &l::Switch,
    ) -> Option<&vectors::bounded_map::observations::ConditionalSites<'_>> {
        self.vector_loans
            .private
            .conditional
            .as_ref()
            .filter(|sites| std::ptr::eq(sites.switch, switch))
    }

    fn enum_dispatch_plan(&self, switch: &l::Switch) -> Result<Option<switch_plan::SwitchPlan>> {
        if let Some(sites) = self.private_enum_sites(switch) {
            let mut cases = sites.cases.clone();
            let (_, fallback) = cases.pop().ok_or("private enum has no checked cases")?;
            return Ok(Some(switch_plan::SwitchPlan::unsigned(
                c::UInt::U32,
                cases,
                fallback,
            )));
        }
        switch_plan::fieldless(switch, &self.records.enums)
    }

    fn switch_subject(
        &mut self,
        switch: &l::Switch,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        match &switch.data.scrutinee {
            l::Scrutinee::Value(operand) => self.operand(operand, env, out),
            l::Scrutinee::Discriminant(place) if self.enum_dispatch_plan(switch)?.is_some() => {
                let (value, ty) = self.read_place(place, env, out)?;
                if !matches!(ty, c::Type::Enum(_)) {
                    return Err("private selector requires its nominal enum".into());
                }
                Ok((
                    self.push(c::Operation::EnumDiscriminant(value), out),
                    c::Type::UInt(c::UInt::U32),
                ))
            }
            _ => Err("scalar Core refuses discriminant switch".into()),
        }
    }

    fn traversal_clone(
        &mut self,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        let [l::Operand::Move(place)] = call.call.args.as_slice() else {
            return Err("private clone requires its original readonly argument".into());
        };
        let (value, ty) = self.read_place(place, env, out)?;
        let c::Type::Record(record) = ty else {
            return Err("private clone requires a checked nominal record".into());
        };
        let layout = &self.records.layouts[record.0];
        if layout.fields.iter().map(|f| f.ty).collect::<Vec<_>>()
            != [c::Type::UInt(c::UInt::U32), c::Type::Bool, c::Type::String]
            || self.locate(&call.dest)?.2 != ty
        {
            return Err("private clone no longer has its checked row layout".into());
        }
        let mut fields = (0..3)
            .map(|field| {
                self.push(
                    c::Operation::RecordField {
                        record: value,
                        field,
                    },
                    out,
                )
            })
            .collect::<Vec<_>>();
        let view = self.push(c::Operation::StringAsStr(fields[2]), out);
        fields[2] = self.push(c::Operation::StringFromStr(view), out);
        Ok((self.push(c::Operation::Record { record, fields }, out), ty))
    }

    // The original-source preflight and actual lowering share these exact
    // signature/place/constant/unwind checks. Actual operand reads still use
    // the live environment and can reject uninitialized values.
    fn call(
        &mut self,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if let Some((is_some, receiver)) = self.option_captures.predicate(call) {
            self.check_unwind_storage(call)?;
            let (option, _) = self.read_place(receiver, env, out)?;
            let tag = self.push(c::Operation::ScalarOptionIsSome(option), out);
            let result = if is_some {
                tag
            } else {
                self.push(c::Operation::Not(tag), out)
            };
            return Ok((result, c::Type::Bool));
        }
        if let Some(op) = self.records.wrapping.operation(call) {
            return self.wrapping_operation(op, call, env, out);
        }
        if self.records.cold_path(call)? {
            self.check_unwind_storage(call)?;
            let value = self.push(c::Operation::Literal(c::Value::Unit), out);
            return Ok((value, c::Type::Unit));
        }
        if let Some(from) = self.records.widening_from(call)? {
            self.check_unwind_storage(call)?;
            let (value, source) = self.operand(&call.call.args[0], env, out)?;
            let target = c::UInt::U64;
            let result = c::Type::UInt(target);
            if source != from || self.locate(&call.dest)?.2 != result {
                return Err("unsigned widening operand or destination mismatch".into());
            }
            return Ok((self.push(c::Operation::Cast { value, target }, out), result));
        }
        if let Some(method) = self.records.word_method(call)? {
            return self.lower_word_method(method, call, env, out);
        }
        if let Some(method) = self.records.extraction(call)? {
            return self.lower_extraction(method, call, env, out);
        }

        if self.option_drops.traversal_clone(call) {
            return self.traversal_clone(call, env, out);
        }
        if let Some(target) = self.option_drops.host_text_target(call) {
            return self.host_call(call, target, env, out);
        }
        if let Some(target) = host_calls::target_with_cleanup(
            call,
            self.records,
            self.fresh_records.owner(call).is_some() || self.vector_appends.returned_call(call),
        )? {
            return self.host_call(call, target, env, out);
        }
        if self.vector_loans.private.index(call)
            || self.records.owned_traversal.is_some()
                && matches!(call.dest.kind,
                l::PlaceKind::Local(id) if self.vector_loans.index.element_type(id).is_some())
        {
            // The intrinsic identity and instantiation check is common to both
            // lanes. The body witness establishes this receiver's private scope.
            if !self.records.vectors.validate_wire_index(call)? {
                return Err("private Vec index lost its checked source operation".into());
            }
            let [l::Operand::Move(receiver), index] = call.call.args.as_slice() else {
                return Err("private Vec index requires a moved readonly receiver".into());
            };
            self.check_unwind_storage(call)?;
            let (vector, vector_type) = self.read_place(receiver, env, out)?;
            let c::Type::Vector(c::VectorElement::Record(record)) = vector_type else {
                return Err("private Vec index requires a checked owned vector value".into());
            };
            let (index, index_type) = self.operand(index, env, out)?;
            let result = c::Type::Record(record);
            if index_type != c::Type::UInt(c::UInt::Usize) || self.locate(&call.dest)?.2 != result {
                return Err("private Vec index mismatched index or element type".into());
            }
            return Ok((
                self.push(c::Operation::VectorIndex { vector, index }, out),
                result,
            ));
        }
        if self.records.vectors.validate_wire_index(call)? {
            let [receiver, index] = call.call.args.as_slice() else {
                unreachable!("checked Vec index shape");
            };
            let (vector, vector_type) = self.operand(receiver, env, out)?;
            let c::Type::WireVector(element) = vector_type else {
                return Err("wire Vec::index requires a checked vector".into());
            };
            let (index, index_type) = self.operand(index, env, out)?;
            let result = c::Type::WireRecord(element);
            if index_type != c::Type::UInt(c::UInt::Usize) || self.locate(&call.dest)?.2 != result {
                return Err("wire Vec::index mismatched index or element type".into());
            }
            return Ok((
                self.push(c::Operation::WireVectorIndex { vector, index }, out),
                result,
            ));
        }
        if self.records.vectors.validate_len_call(call)? {
            let [l::Operand::Move(place)] = call.call.args.as_slice() else {
                unreachable!()
            };
            let l::PlaceKind::Local(id) = place.kind else {
                return Err("Vec::len requires a planned local loan".into());
            };
            if !self.vector_loans.locals.contains(&id) {
                return Err("unplanned Vec::len loan".into());
            }
            let private = self.vector_loans.private.length(call);
            if private {
                self.check_unwind_storage(call)?;
            }
            let (value, ty) = self.read_place(place, env, out)?;
            let length = match ty {
                c::Type::Vector(_) => c::Operation::VectorLength(value),
                c::Type::WireVector(_) if !private => c::Operation::WireVectorLength(value),
                _ => return Err("Vec::len operand is not a vector".into()),
            };
            return Ok((self.push(length, out), c::Type::UInt(c::UInt::Usize)));
        }
        if self
            .records
            .vectors
            .validate_new_call(call, self.option_drops.call_has_elidable_cleanup(call))?
        {
            self.check_unwind_storage(call)?;
            let c::Type::Vector(element) = self.locate(&call.dest)?.2 else {
                return Err("Vec::new destination type mismatch".into());
            };
            let result = self.push(c::Operation::VectorEmpty(element), out);
            return Ok((result, c::Type::Vector(element)));
        }
        if let Some(method) = self.option_drops.patterns.method(call) {
            return self.pattern_call(method, call, env, out);
        }
        if let Some(method) =
            owned_text::prefix::search::checked(self.records, call, self.body_regions)?
        {
            return self.pattern_call(method, call, env, out);
        }
        let checked_cleanup = self.option_drops.call_has_elidable_cleanup(call);
        let byte_view = self.option_drops.byte_view(call);
        if byte_view
            || self
                .records
                .owned_text
                .validate_as_str_call(call, checked_cleanup)?
        {
            self.check_unwind_storage(call)?;
            let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
                return Err("String::as_str requires one moved shared loan".into());
            };
            if !matches!(receiver.kind,l::PlaceKind::Local(id) if self.text_views.loans.contains(&id))
            {
                return Err("String::as_str requires a planned local loan".into());
            }
            let (value, ty) = self.read_place(receiver, env, out)?;
            let output = if byte_view {
                c::Type::ByteSlice
            } else {
                c::Type::Str
            };
            if ty != c::Type::String || self.locate(&call.dest)?.2 != output {
                return Err("String::as_str operand/destination type mismatch".into());
            }
            let view = self.push(c::Operation::StringAsStr(value), out);
            let result = if byte_view {
                self.push(c::Operation::StrAsBytes(view), out)
            } else {
                view
            };
            return Ok((result, output));
        }
        if let Some(method) = self
            .records
            .owned_text
            .validate_str_method(call, checked_cleanup)?
        {
            use owned_text::view::method::Method;
            self.check_unwind_storage(call)?;
            let [l::Operand::Move(input)] = call.call.args.as_slice() else {
                unreachable!("checked scoped str method")
            };
            if !self.text_views.includes_method(input, &call.dest)
                && !self.option_drops.strings.tests_tail(call)
            {
                return Err("str method requires a planned shared String view".into());
            }
            let (value, ty) = self.read_place(input, env, out)?;
            let (operation, result) = match method {
                Method::Trim => (c::Operation::StrTrim(value), c::Type::Str),
                Method::IsEmpty => (c::Operation::StrIsEmpty(value), c::Type::Bool),
                Method::Len => {
                    let bytes = self.push(c::Operation::StrAsBytes(value), out);
                    (
                        c::Operation::ByteSliceLength(bytes),
                        c::Type::UInt(c::UInt::Usize),
                    )
                }
            };
            if ty != c::Type::Str || self.locate(&call.dest)?.2 != result {
                return Err("str method source or destination type mismatch".into());
            }
            return Ok((self.push(operation, out), result));
        }
        if self
            .records
            .owned_text
            .validate_from_str_call(call, checked_cleanup)?
        {
            self.check_unwind_storage(call)?;
            let [argument] = call.call.args.as_slice() else {
                return Err("String::from operand arity mismatch".into());
            };
            let (value, ty) = self.operand(argument, env, out)?;
            if ty != c::Type::Str || self.locate(&call.dest)?.2 != c::Type::String {
                return Err("String::from operand/destination type mismatch".into());
            }
            let result = self.push(c::Operation::StringFromStr(value), out);
            return Ok((result, c::Type::String));
        }
        if let Some(intrinsic) =
            byte_slices::validate_call(call, &self.records.byte_intrinsics, &self.option_drops)?
        {
            self.check_unwind_storage(call)?;
            let expected: &[c::Type] = match intrinsic {
                byte_slices::Intrinsic::Length | byte_slices::Intrinsic::Empty => {
                    &[c::Type::ByteSlice]
                }
                byte_slices::Intrinsic::AsBytes(_) => &[c::Type::Str],
                byte_slices::Intrinsic::Index => {
                    &[c::Type::UInt(c::UInt::Usize), c::Type::ByteSlice]
                }
            };
            if call.call.args.len() != expected.len() {
                return Err("byte slice intrinsic arity mismatch".into());
            }
            let mut values = vec![];
            for (arg, expected) in call.call.args.iter().zip(expected) {
                let (v, t) = self.operand(arg, env, out)?;
                if t != *expected {
                    return Err("byte slice intrinsic operand type mismatch".into());
                }
                values.push(v);
            }
            let (op, result) = match intrinsic {
                byte_slices::Intrinsic::AsBytes(_) => {
                    (c::Operation::StrAsBytes(values[0]), c::Type::ByteSlice)
                }
                byte_slices::Intrinsic::Empty => {
                    let left = self.push(c::Operation::ByteSliceLength(values[0]), out);
                    let ty = c::UInt::Usize;
                    let zero = c::Value::UInt { ty, value: 0 };
                    let right = self.push(c::Operation::Literal(zero), out);
                    (
                        c::Operation::Compare {
                            ty: c::Type::UInt(ty),
                            op: c::Comparison::Equal,
                            left,
                            right,
                        },
                        c::Type::Bool,
                    )
                }
                byte_slices::Intrinsic::Length => (
                    c::Operation::ByteSliceLength(values[0]),
                    c::Type::UInt(c::UInt::Usize),
                ),
                byte_slices::Intrinsic::Index => {
                    if !matches!(call.dest.kind,l::PlaceKind::Local(id) if self.slice_plan.locals.contains(&id))
                    {
                        return Err("unplanned byte index reference".into());
                    }
                    (
                        c::Operation::ByteSliceGet {
                            slice: values[1],
                            index: values[0],
                        },
                        c::Type::UInt(c::UInt::U8),
                    )
                }
            };
            if self.locate(&call.dest)?.2 != result {
                return Err("byte slice intrinsic destination mismatch".into());
            }
            return Ok((self.push(op, out), result));
        }
        let source = selected_call(
            call,
            self.records,
            self.option_drops.call_has_elidable_cleanup(call),
            self.storage_plan.is_some(),
            Some(self.body_regions),
        )?;
        self.check_unwind_storage(call)?;
        let calls = self.calls;
        let signature = calls
            .get(&source)
            .ok_or("scalar call requires a closed compilation unit")?;
        let (_, _, destination_type) = self.locate(&call.dest)?;
        if destination_type != signature.result {
            return Err("LLBC call destination/result mismatch".into());
        }
        if call.call.args.len() != signature.parameters.len() {
            return Err("LLBC call argument arity mismatch".into());
        }
        if self.type_only
            && let Some(transfer) = self.optional_call_move(call, signature)?
        {
            self.option_call_moves
                .insert(std::ptr::from_ref(call), transfer);
        }
        let transfers_option = self
            .option_call_moves
            .contains_key(&std::ptr::from_ref(call));
        let arguments = call
            .call
            .args
            .iter()
            .zip(&signature.parameters)
            .enumerate()
            .map(|(slot, (argument, expected))| {
                let (value, actual) = if let Some(field) = self.option_captures.field(call, slot) {
                    self.storage_read(field, env, out)?
                        .ok_or("readonly Option requires checked private capture storage")?
                } else if transfers_option
                    && matches!(expected, c::Type::OptionalRecord(_))
                    && let l::Operand::Move(place) = argument
                {
                    self.read_place(place, env, out)?
                } else {
                    self.operand(argument, env, out)?
                };
                if actual != *expected {
                    return Err("LLBC call argument type mismatch".into());
                }
                Ok(value)
            })
            .collect::<Result<Vec<_>>>()?;
        let value = self.push(
            c::Operation::Call {
                function: signature.function,
                arguments,
            },
            out,
        );
        Ok((value, signature.result))
    }
    fn fresh(&mut self) -> c::ValueId {
        let v = c::ValueId(self.next);
        self.next += 1;
        v
    }
    fn locate(&self, p: &l::Place) -> Result<(l::Id, Vec<usize>, c::Type)> {
        if let l::PlaceKind::Local(id) = p.kind
            && let Some(ty) = self.option_drops.patterns.ty(id, self.records.split_pair)?
        {
            return Ok((id, vec![], ty));
        }
        // Only a prevalidated index producer's destination/reference read has
        // this virtual U8 representation. No general scalar reference type.
        if let l::PlaceKind::Local(id) = p.kind
            && self.slice_plan.locals.contains(&id)
        {
            if !matches!(p.ty.get(),l::Type::Ref(_,t,l::Mutability::Shared) if byte_slices::byte(t.get()))
            {
                return Err("planned byte reference type mismatch".into());
            }
            return Ok((id, vec![], c::Type::UInt(c::UInt::U8)));
        }
        if let l::PlaceKind::Projection(base, l::Projection::Deref) = &p.kind
            && let l::PlaceKind::Local(id) = base.kind
            && self.slice_plan.locals.contains(&id)
        {
            if !byte_slices::byte(p.ty.get()) {
                return Err("planned byte dereference type mismatch".into());
            }
            self.locate(base)?;
            return Ok((id, vec![], c::Type::UInt(c::UInt::U8)));
        }
        if let l::PlaceKind::Local(id) = p.kind
            && self.text_views.loans.contains(&id)
        {
            if !matches!(p.ty.get(), l::Type::Ref(_, inner, l::Mutability::Shared)
                if self.records.owned_text.is_string(inner.get()))
                || self.locals.get(&id) != Some(&c::Type::String)
            {
                return Err("planned String loan type mismatch".into());
            }
            return Ok((id, vec![], c::Type::String));
        }
        if let l::PlaceKind::Local(id) = p.kind
            && self.vector_loans.locals.contains(&id)
        {
            let l::Type::Ref(_, inner, l::Mutability::Shared) = p.ty.get() else {
                return Err("planned Vec loan type mismatch".into());
            };
            let expected = self
                .vector_loans
                .local_type(id, inner.get(), self.records)?;
            if self.locals.get(&id) != Some(&expected) {
                return Err("planned Vec loan type mismatch".into());
            }
            return Ok((id, vec![], expected));
        }
        if let l::PlaceKind::Local(id) = p.kind
            && self.vector_loans.private.element(id)
        {
            let l::Type::Ref(region, referent, l::Mutability::Shared) = p.ty.get() else {
                return Err("private Vec element requires its checked readonly type".into());
            };
            let ty = self.records.ty(referent.get())?;
            if !wire_views::body_region(region, self.body_regions)
                || !matches!(ty, c::Type::Record(_))
                || self.locals.get(&id) != Some(&ty)
            {
                return Err("private Vec element has a mismatched nominal layout".into());
            }
            return Ok((id, vec![], ty));
        }
        if let l::PlaceKind::Local(id) = p.kind
            && let Some(element) = self.vector_loans.index.element_type(id)
        {
            if !matches!(p.ty.get(),l::Type::Ref(r,inner,l::Mutability::Shared)
                if wire_views::body_region(r,self.body_regions)
                    && matches!(inner.get(),l::Type::Adt(adt) if adt.id==element))
            {
                return Err("wire Vec element local requires its checked shared type".into());
            }
            return Ok((id, vec![], self.locals[&id]));
        }
        if let l::PlaceKind::Projection(reference, l::Projection::Deref) = &p.kind
            && let l::PlaceKind::Local(id) = reference.kind
            && (self.vector_loans.index.element_type(id).is_some()
                || self.vector_loans.private.element(id))
        {
            if !matches!(reference.ty.get(), l::Type::Ref(_,inner,l::Mutability::Shared)
                if wire_views::same_record(inner.get(),p.ty.get()))
            {
                return Err(
                    "wire Vec element dereference requires the matched nominal type".into(),
                );
            }
            return self.locate(reference);
        }
        let expected = if let l::PlaceKind::Local(id) = p.kind {
            self.vector_appends.local_ty(self.records, id, p.ty.get())?
        } else {
            self.records.ty(p.ty.get())?
        };
        match &p.kind {
            l::PlaceKind::Local(id) => {
                if matches!(expected, c::Type::WireRecord(_))
                    && let l::Type::Ref(region, _, _) = p.ty.get()
                    && !wire_views::body_region(region, self.body_regions)
                {
                    return Err("wire record borrow region out of scope".into());
                }
                if self.locals.get(id) != Some(&expected) {
                    return Err("LLBC place type mismatch".into());
                }
                Ok((*id, vec![], expected))
            }
            l::PlaceKind::Projection(base, l::Projection::Deref)
                if matches!(expected, c::Type::WireRecord(_)) =>
            {
                let (root, path, base_type) = self.locate(base)?;
                if !path.is_empty()
                    || base_type != expected
                    || !matches!(base.ty.get(), l::Type::Ref(_, referent, l::Mutability::Shared)
                        if wire_views::same_record(referent.get(), p.ty.get()))
                {
                    return Err("wire record dereference requires the matching shared loan".into());
                }
                Ok((root, path, expected))
            }
            l::PlaceKind::Projection(base, l::Projection::Field(None, index)) => {
                let (root, mut path, ty) = self.locate(base)?;
                let record = match ty {
                    c::Type::Record(record) => record,
                    c::Type::WireRecord(record) if path.is_empty() => record,
                    _ => return Err("field requires a record".into()),
                };
                let field = self.records.layouts[record.0]
                    .fields
                    .get(*index)
                    .ok_or("unknown LLBC field")?;
                if field.ty != expected {
                    return Err("LLBC projected field type mismatch".into());
                }
                path.push(*index);
                Ok((root, path, expected))
            }
            _ => Err("record frontend refuses references or unsupported projections".into()),
        }
    }
    fn optional_snapshot_local(&self, place: &l::Place) -> Option<l::Id> {
        let l::PlaceKind::Projection(base, l::Projection::Deref) = &place.kind else {
            return None;
        };
        let l::PlaceKind::Local(local) = base.kind else {
            return None;
        };
        (self.optional_parameters.contains(&local)
            && self.records.ty(place.ty.get())
                == Ok(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))))
        .then_some(local)
    }

    fn read_place(
        &mut self,
        p: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if let Some(local) = self.optional_snapshot_local(p) {
            return env
                .get(&local)
                .copied()
                .ok_or_else(|| "uninitialized readonly Option parameter".into());
        }
        if let Some(value) = self.storage_read(p, env, out)? {
            return Ok(value);
        }
        let (root, path, ty) = self.locate(p)?;
        let &(mut value, base_type) = env.get(&root).ok_or("uninitialized record/scalar local")?;
        if let c::Type::WireRecord(record) = base_type
            && !path.is_empty()
        {
            let [field] = path.as_slice() else {
                return Err("nested wire record reads require a separate checked view".into());
            };
            if matches!(ty, c::Type::Vector(_)) {
                return Err("wire Vec field requires a planned length loan".into());
            }
            return self.read_wire_field(record, *field, value, ty, out);
        }
        for field in path {
            value = self.push(
                c::Operation::RecordField {
                    record: value,
                    field,
                },
                out,
            );
        }
        Ok((value, ty))
    }
    fn assign(
        &mut self,
        destination: &l::Place,
        rvalue: &l::Rvalue,
        member_move: Option<l::Id>,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<()> {
        if let Some(transfer) = self.optional_local_move(destination, rvalue)? {
            let &(value, ty) = env
                .get(&transfer.source)
                .ok_or("private Option record move requires a live source")?;
            if ty != transfer.ty {
                return Err("private Option record move has an inconsistent source value".into());
            }
            if !self.type_only {
                if env.contains_key(&transfer.destination) {
                    return Err(optional_records::LIVE_DESTINATION.into());
                }
                env.remove(&transfer.source);
            }
            env.insert(transfer.destination, (value, ty));
            return Ok(());
        }
        if self.take_nested_text(destination, rvalue, env, out)?
            || self.take_result_option(destination, rvalue, env, out)?
            || self.storage_owned_return(destination, rvalue, env, out)?
        {
            return Ok(());
        }
        let (value, ty) = self.rvalue(rvalue, member_move, env, out)?;
        if !self.type_only {
            match rvalue {
                l::Rvalue::Use(operand, _) | l::Rvalue::UnaryOp(_, operand) => {
                    self.consume_enum_moves(std::slice::from_ref(operand), env)?;
                    self.consume_traversal_moves(std::slice::from_ref(operand), env)?;
                }
                l::Rvalue::Aggregate(_, operands) => {
                    self.consume_enum_moves(operands, env)?;
                    self.consume_traversal_moves(operands, env)?;
                }
                _ => {}
            }
        }
        if !self.type_only
            && let Some(source) = member_move
            && env.remove(&source).is_none()
        {
            return Err("wire accumulator member move requires a live source".into());
        }
        self.write_place(destination, value, ty, env, out)
    }
    fn read_wire_field(
        &mut self,
        record: c::RecordId,
        field: usize,
        receiver: c::ValueId,
        ty: c::Type,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let capability = *self
            .records
            .wire_fields
            .get(&(record, field))
            .ok_or("unsupported wire record field layout")?;
        let read = c::Operation::HostCall {
            capability,
            arguments: vec![receiver],
        };
        Ok((self.push(read, out), ty))
    }

    fn capture_private_vector(
        &mut self,
        place: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if let Some((owner, field)) = self.vector_loans.private.owned_input {
            let l::PlaceKind::Projection(base, l::Projection::Field(None, ordinal)) = &place.kind
            else {
                return Err("private Vec capture requires its checked owned field".into());
            };
            if *ordinal != field || !matches!(base.kind, l::PlaceKind::Local(id) if id == owner) {
                return Err("private Vec capture lost its checked owned local".into());
            }
            let (value, ty) = self.read_place(place, env, out)?;
            if !matches!(ty, c::Type::Vector(c::VectorElement::Record(_))) {
                return Err("private owned Vec capture requires its nominal element type".into());
            }
            return Ok((value, ty));
        }
        let Some((owner, field)) = self.vector_loans.private.input else {
            return Err("missing private vector input".into());
        };
        let l::PlaceKind::Projection(base, l::Projection::Field(None, ordinal)) = &place.kind
        else {
            return Err("private Vec capture requires its checked field".into());
        };
        let l::PlaceKind::Projection(receiver, l::Projection::Deref) = &base.kind else {
            return Err("private Vec capture requires inherited readonly storage".into());
        };
        let Some(&(
            value,
            c::Type::RecordRef {
                record,
                access: c::RecordAccess::ReadOnly,
            },
        )) = env.get(&owner)
        else {
            return Err("private Vec capture requires initialized readonly storage".into());
        };
        let ty = self.records.ty(place.ty.get())?;
        if owner == 0
            || *ordinal != field
            || !matches!(receiver.kind, l::PlaceKind::Local(actual) if actual == owner)
            || self.records.ty(base.ty.get())? != c::Type::Record(record)
            || !matches!(ty, c::Type::Vector(c::VectorElement::Record(_)))
            || self
                .records
                .layouts
                .get(record.0)
                .and_then(|layout| layout.fields.get(field))
                .map(|f| f.ty)
                != Some(ty)
        {
            return Err("private Vec capture field or nominal type mismatch".into());
        }
        Ok((
            self.push(
                c::Operation::RecordRead {
                    record: value,
                    field,
                },
                out,
            ),
            ty,
        ))
    }

    fn capture_wire_vector(
        &mut self,
        place: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (root, path, owned) = self.locate(place)?;
        let [field] = path.as_slice() else {
            return Err("wire Vec field requires one checked field".into());
        };
        let Some(&(value, c::Type::WireRecord(record))) = env.get(&root) else {
            return Err("wire Vec field requires an initialized checked record".into());
        };
        let c::Type::Vector(c::VectorElement::Record(element)) = owned else {
            return Err("wire vectors require nominal record elements".into());
        };
        self.read_wire_field(record, *field, value, c::Type::WireVector(element), out)
    }

    fn write_place(
        &mut self,
        p: &l::Place,
        value: c::ValueId,
        ty: c::Type,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<()> {
        if self.storage_write(p, value, ty, env, out)? {
            return Ok(());
        }
        if matches!(p.kind, l::PlaceKind::Projection(_, l::Projection::Deref)) {
            return Err("writes through byte references are refused".into());
        }
        let (root, path, expected) = self.locate(p)?;
        if ty != expected {
            return Err("LLBC assignment/destination type mismatch".into());
        }
        if path.is_empty() {
            env.insert(root, (value, ty));
            return Ok(());
        }
        if matches!(self.locals[&root], c::Type::WireRecord(_)) {
            return Err("writes through checked wire records are refused".into());
        }
        let mut current = env
            .get(&root)
            .ok_or("partial record initialization requires storage lowering")?
            .0;
        let mut parents = vec![];
        for (position, &field) in path.iter().enumerate() {
            parents.push((current, field));
            if position + 1 < path.len() {
                current = self.push(
                    c::Operation::RecordField {
                        record: current,
                        field,
                    },
                    out,
                );
            }
        }
        let mut replacement = value;
        for (record, field) in parents.into_iter().rev() {
            replacement = self.push(
                c::Operation::RecordUpdate {
                    record,
                    field,
                    value: replacement,
                },
                out,
            );
        }
        env.insert(root, (replacement, self.locals[&root]));
        Ok(())
    }
    fn push(&mut self, op: c::Operation, out: &mut Vec<c::Instruction>) -> c::ValueId {
        let id = self.fresh();
        out.push(c::Instruction {
            result: id,
            operation: op,
        });
        id
    }
    fn host_call(
        &mut self,
        call: &l::CallStatement,
        target: l::Id,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let signature = self
            .records
            .host_signatures
            .get(&target)
            .ok_or("unresolved host call")?;
        host_calls::check_regions(call, self.body_regions)?;
        self.check_unwind_storage(call)?;
        if call.call.args.len() != signature.parameters.len()
            || self.locate(&call.dest)?.2 != signature.result
        {
            return Err("host call operand arity or destination type mismatch".into());
        }
        let arguments =
            call.call
                .args
                .iter()
                .zip(&signature.parameters)
                .enumerate()
                .map(|(slot, (operand, &expected))| {
                    if expected == c::Type::Str {
                        host_calls::check_text_operand(operand, self.body_regions)?;
                    }
                    let (value, actual) = if matches!(expected, c::Type::Record(_)) {
                        let owner =
                            self.fresh_records.owner(call).filter(|_| slot == 1).ok_or(
                                "owned host input requires its checked fresh source record",
                            )?;
                        self.read_place(owner, env, out)?
                    } else {
                        self.operand(operand, env, out)?
                    };
                    if actual != expected {
                        return Err("host call operand type mismatch".into());
                    }
                    Ok(value)
                })
                .collect::<Result<_>>()?;
        let value = self.push(
            c::Operation::HostCall {
                capability: signature.capability,
                arguments,
            },
            out,
        );
        Ok((value, signature.result))
    }
    fn check_unwind_storage(&self, call: &l::CallStatement) -> Result<()> {
        for statement in &call.on_unwind.statements {
            if let l::StatementKind::StorageDead(id) = statement.kind
                && !self.locals.contains_key(&id)
            {
                return Err("unknown unwind storage local".into());
            }
        }
        Ok(())
    }
    fn operand(
        &mut self,
        o: &l::Operand,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if let Some(owner) = self.option_captures.payload_copy(o) {
            let ty = self.records.ty(o.ty())?;
            if self.type_only {
                return Ok((self.fresh(), ty));
            }
            return env
                .get(&owner)
                .copied()
                .filter(|(_, actual)| *actual == ty)
                .ok_or_else(|| "Option payload copy requires a live Some arm".into());
        }
        if let Some((payload, field)) = self.option_drops.patterns.projection(o) {
            return self.pattern_copy(payload, field, env, out);
        }
        match o {
            l::Operand::Read(place) => self.const_item(place, out),
            l::Operand::Copy(p, _) | l::Operand::Move(p) => {
                if let l::Type::Adt(adt) = p.ty.get()
                    && self.records.enums.is_candidate(adt)
                    && !self.records.enums.checked_copy_layout(adt)?
                {
                    match o {
                        l::Operand::Copy(..) => {
                            return Err("source Copy requires a fieldless enum Copy witness".into());
                        }
                        l::Operand::Move(_) if !matches!(p.kind, l::PlaceKind::Local(_)) => {
                            return Err(
                                "move-only fieldless enum requires a direct local operand".into()
                            );
                        }
                        _ => {}
                    }
                }
                if let l::Type::Adt(adt) = p.ty.get()
                    && self.records.is_optional(adt)
                    && !self.records.copyable_option(adt)?
                {
                    return Err("optional record operands require an admitted match or move".into());
                }
                if matches!(o, l::Operand::Copy(..))
                    && !self.records.wrapping.copyable(p.ty.get())
                    && (matches!(self.records.ty(p.ty.get())?, c::Type::Record(_))
                        || self.records.is_wire(p.ty.get()))
                {
                    return Err("copies of records are outside the admitted source subset".into());
                }
                if self.records.owned_text.is_string(p.ty.get())
                    && !self.option_drops.strings.consumes(o)
                    && !self.option_drops.strings.takes_field(o)
                    && !self.vector_loans.private.transfers(o)
                    && !self.vector_appends.transfers(o)
                {
                    // The constructor can produce a return value. Source moves
                    // still require validation against initialization and drops.
                    return Err("owned String operands require source move analysis".into());
                }
                if self.records.vectors.element(p.ty.get())?.is_some()
                    && !self.vector_loans.private.transfers(o)
                    && !self.vector_appends.transfers(o)
                    && !self.option_drops.strings.consumes(o)
                    && !matches!((o,&p.kind),(l::Operand::Move(_),l::PlaceKind::Local(id)) if self.moved_vectors.contains(*id))
                {
                    return Err("owned Vec operands require source move analysis".into());
                }
                self.read_place(p, env, out)
            }
            l::Operand::Const(v) => {
                let v = v.get();
                let t = self.records.ty(v.ty.get())?;
                let value = self.records.constant(v)?;
                Ok((self.push(c::Operation::Literal(value), out), t))
            }
        }
    }
    fn rvalue(
        &mut self,
        r: &l::Rvalue,
        member_move: Option<l::Id>,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        match r {
            l::Rvalue::Ref(b) if self.records.owned_text.is_string(b.place.ty.get()) => {
                self.read_place(&b.place, env, out)
            }
            l::Rvalue::Ref(b) if self.vector_loans.private.forwards(b) => {
                let (value, ty) = self.read_place(&b.place, env, out)?;
                let c::Type::Record(record) = ty else {
                    return Err("private Vec forwarding requires its indexed record value".into());
                };
                let access = c::RecordAccess::ReadOnly;
                Ok((
                    self.push(c::Operation::RecordAllocate { value, access }, out),
                    c::Type::RecordRef { record, access },
                ))
            }
            l::Rvalue::Ref(b) if self.vector_loans.private.capture(b) => {
                self.capture_private_vector(&b.place, env, out)
            }
            l::Rvalue::Ref(b)
                if self.vector_loans.private.reborrow(b)
                    || self.vector_loans.index.is_reborrow(b) =>
            {
                wire_views::check_borrow(b)?;
                self.read_place(&b.place, env, out)
            }
            l::Rvalue::Ref(b) if self.records.is_wire(b.place.ty.get()) => {
                wire_views::check_borrow(b)?;
                self.read_place(&b.place, env, out)
            }
            l::Rvalue::Ref(b)
                if self.records.vectors.element(b.place.ty.get())?.is_some()
                    && vectors::length::wire_field(&b.place, self.records, self.body_regions)? =>
            {
                vectors::length::check_borrow(b, self.records)?;
                self.capture_wire_vector(&b.place, env, out)
            }
            l::Rvalue::Ref(b)
                if self.storage_plan.is_some()
                    && matches!(self.records.ty(b.place.ty.get()), Ok(c::Type::Record(_))) =>
            {
                self.storage_borrow(b, env, out)
            }
            l::Rvalue::Ref(b) if self.records.shared_profile.is_some() => {
                if self.records.vectors.element(b.place.ty.get())?.is_some() {
                    vectors::length::check_borrow(b, self.records)?;
                    let (value, ty) = self.read_place(&b.place, env, out)?;
                    return Ok((self.push(c::Operation::Copy(value), out), ty));
                }
                if promoted_str::is_str(b.place.ty.get())
                    && matches!(b.place.kind, l::PlaceKind::Global(_))
                {
                    let text = promoted_str::literal(b, self.records)?;
                    let value = c::Value::Str(text.into());
                    return Ok((self.push(c::Operation::Literal(value), out), c::Type::Str));
                }
                let base = if promoted_str::is_str(b.place.ty.get()) {
                    promoted_str::reborrow(b)?
                } else {
                    byte_slices::reborrow(b)?
                };
                let (value, ty) = self.read_place(base, env, out)?;
                Ok((self.push(c::Operation::Copy(value), out), ty))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), values)
                if self.records.is_result(adt) =>
            {
                let layout = self
                    .records
                    .result_type(adt)?
                    .expect("checked Result identity");
                let [value] = values.as_slice() else {
                    return Err("Result constructor requires one payload".into());
                };
                let (payload, ty) = self.operand(value, env, out)?;
                let arm = result_value::arm(*variant)?;
                if ty != layout.payload(arm) {
                    return Err("Result constructor payload type mismatch".into());
                }
                let op = c::Operation::Result {
                    layout,
                    arm,
                    payload,
                };
                Ok((self.push(op, out), c::Type::Result(layout)))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), values)
                if self.records.is_optional(adt) && self.records.general_option(adt)?.is_some() =>
            {
                let payload = self.records.general_option(adt)?.expect("general Option");
                let op = match (*variant, values.as_slice()) {
                    (crate::option_bindings::NONE_TAG, []) => c::Operation::OptionNone(payload),
                    (crate::option_bindings::SOME_TAG, [value]) => {
                        let (value, ty) = self.operand(value, env, out)?;
                        if ty != payload.ty() {
                            return Err("Option constructor payload type mismatch".into());
                        }
                        c::Operation::OptionSome(value)
                    }
                    _ => return Err("Option constructor variant or arity mismatch".into()),
                };
                Ok((self.push(op, out), c::Type::Option(payload)))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), values)
                if self.records.is_optional(adt) =>
            {
                let record = self.records.optional_record(adt)?;
                if self
                    .records
                    .optional_payload(adt)?
                    .is_some_and(|ty| self.records.is_wire(ty.get()))
                {
                    return Err("wire option construction requires a checked host result".into());
                }
                let op = match (*variant, values.as_slice()) {
                    (crate::option_bindings::NONE_TAG, []) => {
                        c::Operation::OptionalRecordNone(record)
                    }
                    (crate::option_bindings::SOME_TAG, [payload]) => {
                        let (value, ty) = self.operand(payload, env, out)?;
                        if ty != c::Type::Record(record) {
                            return Err("optional record constructor payload type mismatch".into());
                        }
                        c::Operation::OptionalRecordSome(value)
                    }
                    _ => return Err("optional record constructor variant or arity mismatch".into()),
                };
                Ok((self.push(op, out), c::Type::OptionalRecord(record)))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), values)
                if self.records.enums.is_candidate(adt) =>
            {
                let layout = self
                    .records
                    .enums
                    .layout(adt)?
                    .ok_or("missing enum layout")?;
                let discriminant = self.records.enums.constructor_tag(adt, *variant)?;
                if !values.is_empty() {
                    return Err("fieldless enum constructor has operands".into());
                }
                let id = self.push(
                    c::Operation::EnumConstruct {
                        layout,
                        discriminant,
                    },
                    out,
                );
                Ok((id, c::Type::Enum(layout)))
            }
            l::Rvalue::Discriminant(place) => {
                let (value, ty) = self.read_place(place, env, out)?;
                if !matches!(ty, c::Type::Enum(_)) {
                    return Err("discriminant requires a fieldless enum value".into());
                }
                Ok((
                    self.push(c::Operation::EnumDiscriminant(value), out),
                    c::Type::UInt(c::UInt::U32),
                ))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values)
                if unit_adt(adt) && values.is_empty() =>
            {
                Ok((
                    self.push(c::Operation::Literal(c::Value::Unit), out),
                    c::Type::Unit,
                ))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values) => {
                let record = self.records.adt(adt)?;
                let fields = &self.records.layouts[record.0].fields;
                if values.len() != fields.len() {
                    return Err("LLBC record aggregate field count mismatch".into());
                }
                let fields = values
                    .iter()
                    .zip(fields)
                    .map(|(operand, field)| {
                        let (value, ty) = match (field.ty, operand) {
                            (c::Type::String, l::Operand::Move(place))
                                if matches!(place.kind, l::PlaceKind::Local(id)
                                    if member_move == Some(id)) =>
                            {
                                self.read_place(place, env, out)?
                            }
                            _ => self.operand(operand, env, out)?,
                        };
                        if ty != field.ty {
                            return Err("LLBC record aggregate field type mismatch".into());
                        }
                        Ok(value)
                    })
                    .collect::<Result<Vec<_>>>()?;
                Ok((
                    self.push(c::Operation::Record { record, fields }, out),
                    c::Type::Record(record),
                ))
            }
            l::Rvalue::Use(o, _) => {
                let (v, t) = self.operand(o, env, out)?;
                Ok((self.push(c::Operation::Copy(v), out), t))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Cast(target), o)
                if self.records.shared_profile.is_some() =>
            {
                let (value, source) = self.operand(o, env, out)?;
                let target = self.records.ty(target)?;
                if source == c::Type::F64
                    && matches!(target, c::Type::I32 | c::Type::UInt(c::UInt::U32))
                {
                    let op = c::Numeric::Saturate { value, target };
                    return Ok((self.push(c::Operation::Numeric(op), out), target));
                }
                if c::Numeric::accepts_cast(source, target) {
                    let op = c::Numeric::Cast { value, target };
                    return Ok((self.push(c::Operation::Numeric(op), out), target));
                }
                let c::Type::UInt(target) = target else {
                    return Err("unsigned cast requires an unsigned target".into());
                };
                let c::Type::UInt(from) = source else {
                    return Err("unsigned cast requires an unsigned source".into());
                };
                if !from.accepts_cast(target) {
                    return Err("unsupported fixed u64 cast".into());
                }
                Ok((
                    self.push(c::Operation::Cast { value, target }, out),
                    c::Type::UInt(target),
                ))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Neg(l::Overflow::Wrap), o)
                if self.records.shared_profile.is_some() =>
            {
                let (value, ty) = self.operand(o, env, out)?;
                if ty != c::Type::F64 {
                    return Err("float negation requires f64".into());
                }
                Ok((
                    self.push(c::Operation::Numeric(c::Numeric::NegF64(value)), out),
                    ty,
                ))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Neg(l::Overflow::Panic), o)
                if self.records.shared_profile.is_some() =>
            {
                let (right, ty) = self.operand(o, env, out)?;
                if ty != c::Type::I32 {
                    return Err("checked negation requires i32".into());
                }
                let left = self.push(c::Operation::Literal(c::Value::I32(0)), out);
                let op = c::Numeric::CheckedI32 {
                    op: c::Arithmetic::Sub,
                    left,
                    right,
                };
                Ok((self.push(c::Operation::Numeric(op), out), ty))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Not, o) => {
                let (v, t) = self.operand(o, env, out)?;
                if t == c::Type::I32 {
                    let right = self.push(c::Operation::Literal(c::Value::I32(-1)), out);
                    let op = c::Numeric::SignedWord {
                        op: c::WordOp::Xor,
                        left: v,
                        right,
                    };
                    return Ok((self.push(c::Operation::Numeric(op), out), t));
                }
                if t == c::Type::UInt(c::UInt::U32) && self.records.shared_profile.is_some() {
                    let mask = self.push(c::Operation::Literal(words::constant(u32::MAX)), out);
                    return Ok((
                        self.push(
                            c::Operation::Word32 {
                                op: c::WordOp::Xor,
                                left: v,
                                right: mask,
                            },
                            out,
                        ),
                        t,
                    ));
                }
                if t != c::Type::Bool {
                    return Err("not requires bool".into());
                }
                Ok((self.push(c::Operation::Not(v), out), t))
            }
            l::Rvalue::BinaryOp(op, a, b)
                if self.records.shared_profile.is_some()
                    && let Some(direction) = longs::shift(op, a) =>
            {
                self.shift64(direction, a, b, env, out)
            }
            l::Rvalue::BinaryOp(op, a, b)
                if self.records.shared_profile.is_some() && words::accepts(op, a, b) =>
            {
                self.word_operation(op, a, b, env, out)
            }
            l::Rvalue::BinaryOp(op, a, b)
                if self.records.shared_profile.is_some()
                    && let Some(kind) = numeric::binary(op, a, b) =>
            {
                let (left, ty) = self.operand(a, env, out)?;
                let (right, _) = self.operand(b, env, out)?;
                let operation = c::Operation::Numeric(kind.operation(left, right));
                Ok((self.push(operation, out), ty))
            }
            l::Rvalue::BinaryOp(op, a, b) => {
                let (a, at) = self.operand(a, env, out)?;
                let (b, bt) = self.operand(b, env, out)?;
                if at != bt {
                    return Err("LLBC scalar operand type mismatch".into());
                }
                let (op, t) = match op {
                    l::BinaryOp::Add(l::Overflow::Panic) | l::BinaryOp::Sub(l::Overflow::Panic)
                        if let c::Type::UInt(width) = at
                            && (matches!(width, c::UInt::U8 | c::UInt::U32 | c::UInt::U64)
                                || (width == c::UInt::Usize
                                    && self.records.shared_profile.is_some())) =>
                    {
                        (
                            c::Operation::Binary {
                                ty: width,
                                op: if matches!(op, l::BinaryOp::Add(_)) {
                                    c::Arithmetic::Add
                                } else {
                                    c::Arithmetic::Sub
                                },
                                overflow: c::Overflow::Checked,
                                left: a,
                                right: b,
                            },
                            at,
                        )
                    }
                    l::BinaryOp::Eq
                    | l::BinaryOp::Ne
                    | l::BinaryOp::Lt
                    | l::BinaryOp::Gt
                    | l::BinaryOp::Le
                    | l::BinaryOp::Ge => {
                        if !matches!(
                            at,
                            c::Type::Bool | c::Type::UInt(_) | c::Type::I32 | c::Type::F64
                        ) {
                            return Err("scalar comparison requires numbers or bool".into());
                        }
                        if self.records.shared_profile.is_none()
                            && matches!(op, l::BinaryOp::Le | l::BinaryOp::Ge)
                        {
                            return Err("legacy scalar Core refuses comparison".into());
                        }
                        let op = match op {
                            l::BinaryOp::Eq => c::Comparison::Equal,
                            l::BinaryOp::Ne => c::Comparison::NotEqual,
                            l::BinaryOp::Lt => c::Comparison::Less,
                            l::BinaryOp::Le => c::Comparison::LessEqual,
                            l::BinaryOp::Ge => c::Comparison::GreaterEqual,
                            _ => c::Comparison::Greater,
                        };
                        if at == c::Type::Bool
                            && !matches!(op, c::Comparison::Equal | c::Comparison::NotEqual)
                        {
                            return Err("ordered bool comparison".into());
                        }
                        (
                            c::Operation::Compare {
                                ty: at,
                                op,
                                left: a,
                                right: b,
                            },
                            c::Type::Bool,
                        )
                    }
                    _ => return Err("scalar Core refuses binary operation".into()),
                };
                Ok((self.push(op, out), t))
            }
            _ => Err("scalar Core refuses rvalue".into()),
        }
    }
    fn child(&mut self, sequence: Vec<&l::Statement>, env: &Env) -> Result<c::Edge> {
        self.child_with_payload(sequence, env, None)
    }
    fn child_with_payload(
        &mut self,
        sequence: Vec<&l::Statement>,
        env: &Env,
        payload: Option<optional_records::Payload>,
    ) -> Result<c::Edge> {
        if self.blocks.len() >= BLOCK_LIMIT {
            return Err("scalar Core block budget exceeded".into());
        }
        let index = self.blocks.len();
        self.blocks.push(None);
        let mut inner = Env::new();
        let mut params = vec![];
        let mut arguments = vec![];
        if let Some(payload) = payload {
            let parameter = (self.fresh(), payload.ty);
            if let Some(local) = payload.local {
                if env.contains_key(&local) {
                    return Err("optional record payload requires a fresh destination".into());
                }
                inner.insert(local, parameter);
            }
            params.push(parameter);
        }
        for (&local, &(value, t)) in env {
            let p = self.fresh();
            inner.insert(local, (p, t));
            params.push((p, t));
            arguments.push(value);
        }
        self.path(sequence, inner, params, index)?;
        Ok(c::Edge {
            target: c::BlockId(index),
            arguments,
        })
    }
    // Reserve all tests before their targets so every Core edge stays forward.
    // A grouped arm is compiled once; each test transfers the current environment.
    fn integer_switch(
        &mut self,
        switch: &l::Switch,
        plan: switch_plan::SwitchPlan,
        suffix: &[&l::Statement],
        first: DispatchState,
    ) -> Result<()> {
        let switch_plan::SwitchPlan::Integer {
            ty,
            cases,
            fallback,
        } = plan
        else {
            unreachable!("integer lowering requires a validated integer switch plan")
        };
        let initial_env = first.env.clone();
        let mut tests = vec![first];
        for _ in 1..cases.len() {
            if self.blocks.len() >= BLOCK_LIMIT {
                return Err("scalar Core block budget exceeded".into());
            }
            let index = self.blocks.len();
            self.blocks.push(None);
            let mut env = Env::new();
            let mut parameters = vec![];
            for (&local, &(_, ty)) in &initial_env {
                let value = self.fresh();
                env.insert(local, (value, ty));
                parameters.push((value, ty));
            }
            let subject = self.fresh();
            parameters.push((subject, ty));
            tests.push(DispatchState {
                index,
                env,
                parameters,
                instructions: vec![],
                subject,
            });
        }
        let mut arms = vec![];
        for branch in &switch.branches {
            let sequence = branch
                .statements
                .iter()
                .chain(suffix.iter().copied())
                .collect();
            arms.push(self.child(sequence, &initial_env)?.target);
        }
        let indices: Vec<_> = tests.iter().map(|t| c::BlockId(t.index)).collect();
        for (i, mut test) in tests.into_iter().enumerate() {
            let arguments: Vec<_> = test.env.values().map(|v| v.0).collect();
            let target = |arm: usize| c::Edge {
                target: arms[arm],
                arguments: arguments.clone(),
            };
            let terminator = if let Some((tag, arm)) = cases.get(i) {
                let literal = self.push(c::Operation::Literal(tag.clone()), &mut test.instructions);
                let condition = self.push(
                    c::Operation::Compare {
                        ty,
                        op: c::Comparison::Equal,
                        left: test.subject,
                        right: literal,
                    },
                    &mut test.instructions,
                );
                let no = if let Some(&next) = indices.get(i + 1) {
                    let mut arguments = arguments.clone();
                    arguments.push(test.subject);
                    c::Edge {
                        target: next,
                        arguments,
                    }
                } else {
                    target(fallback)
                };
                c::Terminator::Branch {
                    condition,
                    yes: target(*arm),
                    no,
                }
            } else {
                c::Terminator::Jump(target(fallback))
            };
            self.blocks[test.index] = Some(c::Block {
                parameters: test.parameters,
                instructions: test.instructions,
                terminator,
            });
        }
        Ok(())
    }
    fn vacuous_drop(
        &self,
        statement: &l::Statement,
        place: &l::Place,
        env: &mut Env,
    ) -> Result<()> {
        let l::PlaceKind::Local(id) = place.kind else {
            return Err("conditional Vec drop requires an unaliased local".into());
        };
        if !self.moved_vectors.contains(id) && !self.option_drops.is_elidable_drop(statement) {
            return Err("conditional Vec drop is not proved vacuous after one record move".into());
        }
        if !self.type_only
            && (self.vector_loans.private.vacated_drop(statement)
                || self.vector_appends.vacated_drop(statement)
                || self.records.returned_text_fields
                    && self.option_drops.strings.drop_site(statement))
            && env.contains_key(&id)
        {
            return Err("bounded traversal drop still owns its source value".into());
        }
        env.remove(&id);
        Ok(())
    }

    fn consume_traversal_moves(&self, operands: &[l::Operand], env: &mut Env) -> Result<()> {
        for operand in operands {
            if self.vector_loans.private.transfers(operand)
                || self.vector_appends.transfers(operand)
                || self.option_drops.strings.consumes(operand)
            {
                let l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Local(id),
                    ..
                }) = operand
                else {
                    return Err("bounded traversal requires a direct local move".into());
                };
                if env.remove(id).is_none() {
                    return Err("bounded traversal move requires initialized ownership".into());
                }
            }
        }
        Ok(())
    }

    fn consume_enum_moves(&self, operands: &[l::Operand], env: &mut Env) -> Result<()> {
        for operand in operands {
            if let l::Operand::Move(place) = operand
                && let l::Type::Adt(adt) = place.ty.get()
                && self.records.enums.is_candidate(adt)
                && !self.records.enums.checked_copy_layout(adt)?
            {
                let l::PlaceKind::Local(id) = place.kind else {
                    return Err("move-only fieldless enum requires a direct local operand".into());
                };
                if env.remove(&id).is_none() {
                    return Err("move-only fieldless enum requires a live owned local".into());
                }
            }
        }
        Ok(())
    }
    fn effect(
        &mut self,
        s: &l::Statement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<()> {
        if self.array_effect(s, env, out)? {
            return Ok(());
        }
        match &s.kind {
            l::StatementKind::PlaceMention(_)
                if self.option_captures.erases(s) || self.option_drops.traversal_mention(s) => {}
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                if !self.locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                env.remove(id);
                if let Some(payload) = self.option_drops.patterns.payload(*id) {
                    env.remove(&payload);
                }
            }
            l::StatementKind::Borrowck(_) if self.option_captures.erases(s) => {}
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                if !self.storage_fake_read(place, env)? {
                    let (root, _, _) = self.locate(place)?;
                    if !matches!(self.locals[&root], c::Type::WireRecord(_)) {
                        self.read_place(place, env, out)?;
                    } else if !env.contains_key(&root) {
                        return Err("uninitialized wire record in borrow check".into());
                    }
                }
            }
            l::StatementKind::Assign(..)
                if self.vector_appends.is_reservation(s)
                    || self.option_captures.erases(s)
                    || self.fresh_records.assignment(s) => {}
            l::StatementKind::Assign(place, value) => {
                self.assign(
                    place,
                    value,
                    self.vector_loans.wire_member_move(s),
                    env,
                    out,
                )?;
            }
            l::StatementKind::Call(call) if self.records.literal_panic.constructor(call) => {}
            l::StatementKind::Call(call) => {
                if self.vector_append_effect(call, env, out)? {
                    return Ok(());
                }
                let (value, result) = self.call(call, env, out)?;
                if self.option_drops.traversal_clone(call) {
                    let [l::Operand::Move(place)] = call.call.args.as_slice() else {
                        return Err("private clone requires its original readonly argument".into());
                    };
                    let l::PlaceKind::Local(local) = place.kind else {
                        return Err("private clone requires its original local loan".into());
                    };
                    env.remove(&local)
                        .ok_or("private clone requires a live row loan")?;
                    self.write_place(&call.dest, value, result, env, out)?;
                    return Ok(());
                }
                if let Some(transfer) = self.option_drops.strings.transfer(s) {
                    for source in &transfer.sources {
                        env.remove(source).ok_or("missing String operand")?;
                    }
                    if transfer.destination.is_some_and(|id| env.contains_key(&id)) {
                        return Err("String call requires a fresh destination".into());
                    }
                }
                self.consume_enum_moves(&call.call.args, env)?;
                if let Some(transfer) = self.option_call_moves.get(&std::ptr::from_ref(call)) {
                    for source in &transfer.sources {
                        env.remove(source);
                    }
                    if transfer
                        .destination
                        .is_some_and(|destination| env.contains_key(&destination))
                    {
                        return Err(optional_records::LIVE_DESTINATION.into());
                    }
                }
                self.write_place(&call.dest, value, result, env, out)?;
                if self.storage_plan.is_some() {
                    for (slot, argument) in call.call.args.iter().enumerate() {
                        if self.option_captures.field(call, slot).is_some() {
                            continue;
                        }
                        if let l::Operand::Move(place) = argument
                            && !matches!(place.kind, l::PlaceKind::Local(id)
                                if self.text_views.loans.contains(&id)
                                    || self.fresh_records.marker(id)
                                    || self.vector_loans.private.vector_loans.contains(&id)
                                    || self.records.owned_traversal.is_some() && self.vector_loans.locals.contains(&id))
                            && matches!(self.records.ty(place.ty.get())?, c::Type::RecordRef { .. })
                        {
                            let l::PlaceKind::Local(id) = place.kind else {
                                return Err("reference move requires local".into());
                            };
                            env.remove(&id);
                        }
                    }
                }
            }
            l::StatementKind::Drop { place, .. } => self.vacuous_drop(s, place, env)?,
            _ => return Err("not a scalar effect".into()),
        }
        Ok(())
    }
    fn path(
        &mut self,
        sequence: Vec<&l::Statement>,
        mut env: Env,
        parameters: Vec<(c::ValueId, c::Type)>,
        index: usize,
    ) -> Result<()> {
        let mut out = vec![];
        for (position, s) in sequence.iter().enumerate() {
            match &s.kind {
                l::StatementKind::StorageLive(_)
                | l::StatementKind::StorageDead(_)
                | l::StatementKind::Borrowck(_)
                | l::StatementKind::Assign(..)
                | l::StatementKind::Drop { .. }
                | l::StatementKind::Call(_) => self.effect(s, &mut env, &mut out)?,
                l::StatementKind::PlaceMention(_)
                    if self.option_captures.erases(s) || self.option_drops.traversal_mention(s) =>
                {
                    self.effect(s, &mut env, &mut out)?;
                }
                l::StatementKind::Switch(switch) => {
                    if let Some(plan) = self.result_match(switch, &sequence[position + 1..])? {
                        let (result, _) = self.read_place(plan.subject, &env, &mut out)?;
                        env.remove(&plan.subject_local);
                        let ok = self.child_with_payload(
                            plan.ok.statements,
                            &env,
                            Some(plan.ok.payload),
                        )?;
                        let err = self.child_with_payload(
                            plan.err.statements,
                            &env,
                            Some(plan.err.payload),
                        )?;
                        self.blocks[index] = Some(c::Block {
                            parameters,
                            instructions: out,
                            terminator: c::Terminator::MatchResult { result, ok, err },
                        });
                        return Ok(());
                    }
                    let enum_plan = self.enum_dispatch_plan(switch)?;
                    if matches!(switch.data.scrutinee, l::Scrutinee::Discriminant(_))
                        && enum_plan.is_none()
                    {
                        let plan = self.optional_match(switch)?;
                        let (option, option_type) = self.read_place(plan.option, &env, &mut out)?;
                        let suffix = &sequence[position + 1..];
                        let none_sequence = plan
                            .none
                            .statements
                            .iter()
                            .chain(suffix.iter().copied())
                            .collect();
                        let none = self.child(none_sequence, &env)?;
                        if plan.payload.local == Some(plan.option_local)
                            || option_type != c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))
                        {
                            env.remove(&plan.option_local);
                        }
                        let some_sequence =
                            plan.some.iter().chain(suffix.iter().copied()).collect();
                        // The live scalar ABI must distinguish an ignored
                        // payload from a binding whose value is later unused.
                        if self.records.checked_options
                            && plan.payload.local.is_none()
                            && matches!(
                                option_type,
                                c::Type::Option(
                                    c::OptionPayload::I32
                                        | c::OptionPayload::F64
                                        | c::OptionPayload::UInt(c::UInt::U32)
                                        | c::OptionPayload::Bool
                                )
                            )
                        {
                            let condition =
                                self.push(c::Operation::ScalarOptionIsSome(option), &mut out);
                            let yes = self.child(some_sequence, &env)?;
                            self.blocks[index] = Some(c::Block {
                                parameters,
                                instructions: out,
                                terminator: c::Terminator::Branch {
                                    condition,
                                    yes,
                                    no: none,
                                },
                            });
                            return Ok(());
                        }
                        let some =
                            self.child_with_payload(some_sequence, &env, Some(plan.payload))?;
                        self.blocks[index] = Some(c::Block {
                            parameters,
                            instructions: out,
                            terminator: c::Terminator::MatchOptionalRecord { option, some, none },
                        });
                        return Ok(());
                    }
                    let (condition, ty) = self.switch_subject(switch, &env, &mut out)?;
                    let dispatch = match enum_plan {
                        Some(plan) => plan,
                        None => switch_plan::validate(switch, ty)?,
                    };
                    let arms = match dispatch {
                        plan @ switch_plan::SwitchPlan::Integer { .. } => {
                            return self.integer_switch(
                                switch,
                                plan,
                                &sequence[position + 1..],
                                DispatchState {
                                    index,
                                    env,
                                    parameters,
                                    instructions: out,
                                    subject: condition,
                                },
                            );
                        }
                        switch_plan::SwitchPlan::Bool(arms) => arms,
                    };
                    let mut edges = vec![];
                    for arm in arms {
                        let branch = &switch.branches[arm];
                        let next = branch
                            .statements
                            .iter()
                            .chain(sequence[position + 1..].iter().copied())
                            .collect();
                        edges.push(self.child(next, &env)?);
                    }
                    let no = edges.remove(0);
                    let yes = edges.remove(0);
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator: c::Terminator::Branch { condition, yes, no },
                    });
                    return Ok(());
                }
                l::StatementKind::Assert(site) => {
                    let success = self.child(sequence[position + 1..].to_vec(), &env)?;
                    let terminator = self.assertion_branch(site, &env, &mut out, success)?;
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator,
                    });
                    return Ok(());
                }
                l::StatementKind::Panic(panic) => {
                    self.panic_inputs(panic, &env)?;
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator: c::Terminator::Trap(c::Trap::Explicit),
                    });
                    return Ok(());
                }
                l::StatementKind::Return => {
                    let result = env.get(&0).ok_or("uninitialized return local")?.0;
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator: c::Terminator::Return(result),
                    });
                    return Ok(());
                }
                _ => return Err("scalar Core refuses statement/effect".into()),
            }
        }
        Err("scalar Core path has no return".into())
    }
}

// Validate the original structure too: CPS suffixes may be unreachable on one
// path, but unsupported effects must never disappear behind an early return.
pub(crate) fn scan(block: &l::Block) -> Result<()> {
    scan_with(
        block,
        &RecordContext::default(),
        &optional_drops::Plan::default(),
        false,
        None,
    )
}
pub(crate) fn scan_with(
    block: &l::Block,
    records: &RecordContext<'_>,
    option_drops: &optional_drops::Plan,
    storage: bool,
    wire_index: Option<&vectors::index::Plan>,
) -> Result<()> {
    scan_with_sites(
        block,
        records,
        option_drops,
        storage,
        SourceSites {
            arrays: &Default::default(),
            appends: &Default::default(),
            option_captures: &Default::default(),
            fresh_records: &Default::default(),
        },
        wire_index,
    )
}

#[derive(Clone, Copy)]
pub(crate) struct SourceSites<'plan, 'body> {
    pub(crate) arrays: &'plan private_arrays::Plan<'body>,
    pub(crate) appends: &'plan vector_appends::Sites<'body>,
    pub(crate) option_captures: &'plan readonly_option::Captures<'body>,
    pub(crate) fresh_records: &'plan fresh_host_records::Bound<'body>,
}

pub(crate) fn scan_with_sites(
    block: &l::Block,
    records: &RecordContext<'_>,
    option_drops: &optional_drops::Plan,
    storage: bool,
    sites: SourceSites<'_, '_>,
    wire_index: Option<&vectors::index::Plan>,
) -> Result<()> {
    scan_at(block, 0, records, option_drops, storage, sites, wire_index)
}
fn scan_at(
    block: &l::Block,
    depth: usize,
    records: &RecordContext<'_>,
    option_drops: &optional_drops::Plan,
    storage: bool,
    sites: SourceSites<'_, '_>,
    wire_index: Option<&vectors::index::Plan>,
) -> Result<()> {
    let intrinsics = &records.byte_intrinsics;
    let mut returned = false;
    for statement in &block.statements {
        if returned
            && !matches!(
                statement.kind,
                l::StatementKind::StorageLive(_) | l::StatementKind::StorageDead(_)
            )
        {
            return Err("statement after LLBC return".into());
        }
        if sites.arrays.contains(statement) {
            continue;
        }
        match &statement.kind {
            l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_)
            | l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
            l::StatementKind::PlaceMention(_)
                if sites.option_captures.erases(statement)
                    || option_drops.traversal_mention(statement) => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values),
            ) if unit_adt(adt) && values.is_empty() => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), operands),
            ) if records.enums.is_candidate(adt) => {
                records.enums.constructor_tag(adt, *variant)?;
                if !operands.is_empty() {
                    return Err("fieldless enum constructor has operands".into());
                }
            }
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(_), None), _),
            ) if records.is_optional(adt) || records.is_result(adt) => {}
            l::StatementKind::Assign(_, l::Rvalue::Discriminant(place)) if matches!(place.ty.get(), l::Type::Adt(adt) if records.enums.is_candidate(adt)) =>
                {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(_, None, None), _),
            ) => {}
            l::StatementKind::Assign(_, l::Rvalue::BinaryOp(op, a, b))
                if records.shared_profile.is_some()
                    && (longs::shift(op, a).is_some()
                        || words::accepts(op, a, b)
                        || numeric::binary(op, a, b).is_some()) => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::UnaryOp(l::UnaryOp::Neg(l::Overflow::Panic | l::Overflow::Wrap), _),
            ) if records.shared_profile.is_some() => {}
            l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Read(place), _)) => {
                const_items::check(records, place)?;
            }
            l::StatementKind::Assign(
                _,
                l::Rvalue::Use(_, _)
                | l::Rvalue::BinaryOp(
                    l::BinaryOp::Eq
                    | l::BinaryOp::Ne
                    | l::BinaryOp::Lt
                    | l::BinaryOp::Gt
                    | l::BinaryOp::Le
                    | l::BinaryOp::Ge
                    | l::BinaryOp::Add(l::Overflow::Panic)
                    | l::BinaryOp::Sub(l::Overflow::Panic),
                    _,
                    _,
                )
                | l::Rvalue::UnaryOp(l::UnaryOp::Not | l::UnaryOp::Cast(_), _),
            ) => {}
            l::StatementKind::Switch(switch) => {
                for branch in &switch.branches {
                    scan_at(
                        branch,
                        depth,
                        records,
                        option_drops,
                        storage,
                        sites,
                        wire_index,
                    )?;
                }
            }
            l::StatementKind::Assign(..)
                if sites.appends.is_reservation(statement)
                    || (!storage && sites.option_captures.erases(statement))
                    || sites.fresh_records.assignment(statement) => {}
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if records.owned_text.is_string(b.place.ty.get()) => {}
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if wire_index.is_some_and(|plan| plan.is_reborrow(b)) =>
            {
                wire_views::check_borrow(b)?;
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(b)) if records.is_wire(b.place.ty.get()) => {
                wire_views::check_borrow(b)?;
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if records.shared_profile.is_some()
                    && records.vectors.element(b.place.ty.get())?.is_some() =>
            {
                vectors::length::check_borrow(b, records)?;
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if records.shared_profile.is_some() && promoted_str::is_str(b.place.ty.get()) =>
            {
                if matches!(b.place.kind, l::PlaceKind::Global(_)) {
                    promoted_str::literal(b, records)?;
                } else {
                    promoted_str::reborrow(b)?;
                }
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(b))
                if !intrinsics.is_empty() && byte_slices::borrow_candidate(b) =>
            {
                byte_slices::reborrow(b)?;
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(b)) if storage => {
                crate::llbc_storage_plan::validate_unit_metadata(b)?;
            }
            l::StatementKind::Drop {
                place,
                fn_ptr,
                kind,
                on_unwind: _,
            } if option_drops.is_elidable_drop(statement)
                || records
                    .vectors
                    .validate_drop_metadata(place, fn_ptr, kind)? => {}
            l::StatementKind::Call(call)
                if sites.appends.field(call).is_some()
                    || option_drops.byte_view(call)
                    || sites.option_captures.predicate(call).is_some()
                    || option_drops.traversal_clone(call)
                    || option_drops.patterns.method(call).is_some()
                    || owned_text::prefix::search::candidate(records, call).is_some() => {}
            l::StatementKind::Call(call) if records.literal_panic.constructor(call) => {}
            l::StatementKind::Call(call) if option_drops.host_text_target(call).is_some() => {}
            l::StatementKind::Call(call) => {
                if records.word_method(call)?.is_none()
                    && !records.cold_path(call)?
                    && records.widening_from(call)?.is_none()
                    && records.extraction(call)?.is_none()
                    && !records.vectors.validate_len_call(call)?
                    && !records.vectors.validate_wire_index(call)?
                    && !records
                        .vectors
                        .validate_new_call(call, option_drops.call_has_elidable_cleanup(call))?
                    && !records.owned_text.validate_from_str_call(
                        call,
                        option_drops.call_has_elidable_cleanup(call),
                    )?
                    && !records
                        .owned_text
                        .validate_as_str_call(call, option_drops.call_has_elidable_cleanup(call))?
                    && records
                        .owned_text
                        .validate_str_method(call, option_drops.call_has_elidable_cleanup(call))?
                        .is_none()
                    && byte_slices::validate_call(call, intrinsics, option_drops)?.is_none()
                    && host_calls::target_with_cleanup(
                        call,
                        records,
                        sites.fresh_records.owner(call).is_some()
                            || sites.appends.returned_call(call),
                    )?
                    .is_none()
                {
                    selected_call(
                        call,
                        records,
                        option_drops.call_has_elidable_cleanup(call),
                        storage,
                        None,
                    )?;
                }
            }
            l::StatementKind::Loop(body) => scan_at(
                body,
                depth + 1,
                records,
                option_drops,
                storage,
                sites,
                wire_index,
            )?,
            l::StatementKind::Break(level) | l::StatementKind::Continue(level) => {
                if *level >= depth {
                    return Err("loop jump has no target".into());
                }
                returned = true;
            }
            l::StatementKind::Assert(site) => assertions::check(site, records)?,
            l::StatementKind::Panic(panic) => {
                if !records.literal_panic.panic(panic) {
                    assertions::check_target(&panic.call, records)?;
                }
                returned = true;
            }
            l::StatementKind::Return => returned = true,
            _ => return Err("scalar Core refuses statement/effect".into()),
        }
    }
    Ok(())
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;
    fn uint() -> l::Untagged<l::Type> {
        l::Untagged::Untagged(l::Type::Scalar(l::Scalar::Integer(
            l::IntegerType::Unsigned("U32".into()),
        )))
    }
    fn tag(n: &str) -> l::Untagged<l::Constant> {
        l::Untagged::Untagged(l::Constant {
            ty: uint(),
            kind: l::ConstantKind::Integer(l::IntegerConstant::Unsigned("U32".into(), n.into())),
        })
    }
    fn arm(n: &str) -> l::Block {
        l::Block {
            statements: vec![
                l::Statement {
                    kind: l::StatementKind::Assign(
                        l::Place {
                            kind: l::PlaceKind::Local(0),
                            ty: uint(),
                        },
                        l::Rvalue::Use(l::Operand::Const(tag(n)), serde_json::json!("Yes")),
                    ),
                },
                l::Statement {
                    kind: l::StatementKind::Return,
                },
            ],
        }
    }
    fn switch() -> l::Switch {
        l::Switch {
            data: l::SwitchData {
                scrutinee: l::Scrutinee::Value(l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Local(1),
                    ty: uint(),
                })),
                branches: vec![(tag("0"), 0), (tag("7"), 0), (tag("4294967295"), 1)],
                fallback: Some(2),
            },
            branches: vec![arm("10"), arm("20"), arm("30")],
        }
    }
    fn compile(switch: &l::Switch, checked: bool) -> Result<c::ValidatedFunction> {
        let t = c::Type::UInt(c::UInt::U32);
        let p = c::ValueId(0);
        let env = BTreeMap::from([(1, (p, t))]);
        let mut lower = Lower {
            body_regions: 0,
            storage_plan: None,
            type_only: false,
            arrays: Default::default(),
            slice_plan: byte_slices::Plan::default(),
            vector_loans: Default::default(),
            vector_appends: Default::default(),
            option_captures: Default::default(),
            option_call_moves: Default::default(),
            option_source_locals: Default::default(),
            fresh_records: Default::default(),
            optional_parameters: Default::default(),
            text_views: Default::default(),
            moved_vectors: moved_vectors::Plan::default(),
            option_drops: optional_drops::Plan::default(),
            calls: &BTreeMap::new(),
            records: &RecordContext::default(),
            locals: BTreeMap::from([(0, t), (1, t)]),
            next: 1,
            blocks: vec![None],
        };
        let mut instructions = vec![];
        let subject = if checked {
            let one = lower.push(
                c::Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 1,
                }),
                &mut instructions,
            );
            lower.push(
                c::Operation::Binary {
                    ty: c::UInt::U32,
                    op: c::Arithmetic::Add,
                    overflow: c::Overflow::Checked,
                    left: p,
                    right: one,
                },
                &mut instructions,
            )
        } else {
            p
        };
        lower.integer_switch(
            switch,
            switch_plan::validate(switch, t)?,
            &[],
            DispatchState {
                index: 0,
                env,
                parameters: vec![(p, t)],
                instructions,
                subject,
            },
        )?;
        c::Function {
            parameters: vec![t],
            result: t,
            blocks: lower
                .blocks
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or("unfinished tests")?,
        }
        .validate(c::PointerWidth::Bits64)
        .map_err(|e| format!("{e}"))
    }
    fn value(n: u32) -> c::Value {
        c::Value::UInt {
            ty: c::UInt::U32,
            value: n.into(),
        }
    }
    #[test]
    fn grouped_tags_share_arms_and_full_width_values_dispatch_correctly() {
        let f = compile(&switch(), false).unwrap();
        for (input, expected) in [(0, 10), (7, 10), (1, 30), (0x80000000, 30), (u32::MAX, 20)] {
            assert_eq!(f.execute(&[value(input)]), Ok(value(expected)));
        }
        let returns = f
            .ir()
            .blocks
            .iter()
            .filter(|b| matches!(b.terminator, c::Terminator::Return(_)))
            .count();
        assert_eq!(returns, 3, "grouped literals must share one compiled arm");
        let targets: Vec<_> = f
            .ir()
            .blocks
            .iter()
            .filter_map(|b| match &b.terminator {
                c::Terminator::Branch { yes, .. } => Some(yes.target),
                _ => None,
            })
            .collect();
        assert_eq!(targets[0], targets[1]);
    }
    #[test]
    fn checked_subject_executes_once_before_any_dispatch() {
        let f = compile(&switch(), true).unwrap();
        for (input, expected) in [(0, 30), (6, 10), (u32::MAX - 1, 20)] {
            assert_eq!(f.execute(&[value(input)]), Ok(value(expected)));
        }
        assert_eq!(
            f.execute(&[value(u32::MAX)]),
            Err(c::ExecutionError::Trap(c::Trap::Overflow))
        );
        let additions = f
            .ir()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i.operation, c::Operation::Binary { .. }))
            .count();
        assert_eq!(additions, 1);
    }
    #[test]
    fn malformed_literal_dispatch_refuses() {
        for mutation in 0..10 {
            let mut s = switch();
            match mutation {
                0 => s.data.fallback = None,
                1 => s.data.fallback = Some(99),
                2 => s.data.branches[0].1 = 99,
                3 => s.data.branches.push((tag("7"), 1)),
                4 => s.data.branches[0].0 = tag("4294967296"),
                5 => s.data.branches[0].0 = tag("-1"),
                6 => s.branches.push(arm("99")),
                7 => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.kind = l::ConstantKind::Integer(l::IntegerConstant::Unsigned(
                        "U8".into(),
                        "0".into(),
                    ));
                }
                8 => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.ty = l::Untagged::Untagged(l::Type::Scalar(l::Scalar::Bool));
                }
                _ => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.kind = l::ConstantKind::Bool(false);
                }
            }
            assert!(compile(&s, false).is_err(), "mutation {mutation} admitted");
        }
    }
}
