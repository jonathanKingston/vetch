//! Structural plans and a narrower admission policy for private record loans.
//! The public analyze API alone never authorizes executable lowering.
//! Region identities are retained, never interpreted as a lifetime certificate.
use crate::{
    llbc as l,
    scalar_core::{
        fresh_host_records, owned_text::view::readonly_field::StableOwner, readonly_option,
        vectors::projected_push,
    },
};
mod conditional;
mod fresh_arm;
mod hosted_text_suffix;
pub(crate) mod owned_traversal;
mod owner_liveness;
mod readonly_flow;
mod readonly_frame;
mod readonly_loop_effects;
mod readonly_option_loop;
mod reservation;
mod scalar_exits;
pub(crate) mod split;
mod transfer;
use hosted_text_suffix::HostedTextSuffix;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegionIdentity {
    Body(l::Id),
    Free(l::Id),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Shared,
    Writable,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Unit,
    Bool,
    U32,
    Usize,
    OptionalU32,
    OptionalString,
    OptionalRecord(l::Id),
    Result {
        ok: Box<Shape>,
        err: Box<Shape>,
    },
    SharedOptionalU32(RegionIdentity),
    SharedString(RegionIdentity),
    Vector(Box<Shape>),
    VectorReference {
        region: RegionIdentity,
        element: Box<Shape>,
        access: Access,
    },
    Str,
    String,
    Enum(l::Id),
    Record(l::Id),
    Reference {
        region: RegionIdentity,
        record: l::Id,
        access: Access,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoragePlace {
    pub local: l::Id,
    pub dereference: bool,
    pub fields: Vec<usize>,
    pub shape: Shape,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowSite {
    /// Zero-based position in this function's top-level statement sequence.
    pub statement: usize,
    pub destination: l::Id,
    pub place: StoragePlace,
    pub two_phase: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OwnedReturn {
    pub(crate) statement: usize,
    pub(crate) owner: l::Id,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionPlan {
    pub declaration: l::Id,
    pub parameters: Vec<Shape>,
    pub result: Shape,
    pub storage_locals: BTreeSet<l::Id>,
    pub(crate) owned_return: Option<OwnedReturn>,
    pub borrows: Vec<BorrowSite>,
    pub callees: BTreeSet<l::Id>,
    pub(crate) unwind_owners: BTreeMap<usize, UnwindOwner>,
    pub(crate) drop_owners: BTreeMap<usize, UnwindOwner>,
    pub(crate) vector_appends: Vec<VectorAppendSite>,
    pub(crate) readonly_options: Vec<readonly_option::Site>,
    pub(crate) readonly_option_mentions: BTreeSet<l::Id>,
    hosted_text_suffix: Option<HostedTextSuffix>,
    fresh_host_records: Vec<fresh_host_records::Witness>,
    record_value_result: bool,
    pub(crate) readonly_frame: bool,
    pub(crate) owned_reader: bool,
    pub(crate) owned_traversal: Option<l::Id>,
    pub(crate) readonly_field_owner: Option<StableOwner>,
    erased_panic_locals: BTreeSet<l::Id>,
    plain_panic: crate::scalar_core::literal_panic::Plan,
    readonly_loops: BTreeSet<usize>,
    pub(crate) readonly_payloads: BTreeSet<l::Id>,
    value_calls: BTreeSet<l::Id>,
    capacity_call_loans: BTreeMap<usize, Vec<CapacityCallLoan>>,
}

impl FunctionPlan {
    // The literal witness validates adjacency, exact single-use temporaries,
    // promoted text, target declarations and both cleanup paths. Scalar Core
    // still lowers the original body, including the terminal trap.
    fn panic_site(&self, kind: &l::StatementKind) -> bool {
        match kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                self.plain_panic.erased_local(*id) || self.plain_panic.text_local(*id)
            }
            l::StatementKind::Assign(dst, l::Rvalue::Ref(_)) => {
                matches!(dst.kind,l::PlaceKind::Local(id) if self.plain_panic.text_local(id))
            }
            l::StatementKind::Call(call) => self.plain_panic.constructor(call),
            l::StatementKind::Panic(panic) => self.plain_panic.panic(panic),
            _ => false,
        }
    }

    #[cfg(test)]
    pub(crate) fn traversal_test(declaration: l::Id, model: l::Id, output: l::Id) -> Self {
        Self::empty(
            declaration,
            vec![Shape::Reference {
                region: RegionIdentity::Free(0),
                record: model,
                access: Access::Shared,
            }],
            Shape::Record(output),
        )
    }

    fn empty(declaration: l::Id, parameters: Vec<Shape>, result: Shape) -> Self {
        Self {
            declaration,
            parameters,
            result,
            storage_locals: BTreeSet::new(),
            owned_return: None,
            borrows: vec![],
            callees: BTreeSet::new(),
            unwind_owners: BTreeMap::new(),
            drop_owners: BTreeMap::new(),
            vector_appends: vec![],
            readonly_options: vec![],
            readonly_option_mentions: BTreeSet::new(),
            hosted_text_suffix: None,
            fresh_host_records: vec![],
            record_value_result: false,
            readonly_frame: false,
            owned_reader: false,
            owned_traversal: None,
            readonly_field_owner: None,
            erased_panic_locals: BTreeSet::new(),
            plain_panic: Default::default(),
            readonly_loops: BTreeSet::new(),
            readonly_payloads: BTreeSet::new(),
            value_calls: BTreeSet::new(),
            capacity_call_loans: BTreeMap::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VectorAppendSite {
    pub(crate) reservation: usize,
    pub(crate) call: usize,
    call_statement_id: l::Id,
    pub(crate) loan: l::Id,
    pub(crate) owner: l::Id,
    pub(crate) max_len_before: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CapacityCallLoan {
    callee: l::Id,
    argument: usize,
    footprint: projected_push::capacity::CallFootprint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct UnwindOwner {
    pub(crate) local: l::Id,
    pub(crate) record: l::Id,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoragePlan {
    pub functions: Vec<FunctionPlan>,
}
fn empty_except_regions(g: &l::Generics) -> Result<()> {
    if g.iter().any(|(k, v)| k != "regions" && !v.is_empty()) {
        return Err("storage plan refuses non-region generics".into());
    }
    Ok(())
}
fn region(v: &Value) -> Result<RegionIdentity> {
    if let Some(id) = v.get("Body").and_then(Value::as_u64)
        && v.as_object().is_some_and(|o| o.len() == 1)
    {
        return Ok(RegionIdentity::Body(
            id.try_into().map_err(|_| "region overflow")?,
        ));
    }
    if let Some(free) = v
        .get("Var")
        .and_then(|v| v.get("Free"))
        .and_then(Value::as_u64)
        && v.as_object().is_some_and(|o| o.len() == 1)
        && v["Var"].as_object().is_some_and(|o| o.len() == 1)
    {
        return Ok(RegionIdentity::Free(
            free.try_into().map_err(|_| "region overflow")?,
        ));
    }
    Err("storage plan requires explicit supported region identity".into())
}
#[derive(Clone, Copy, Default)]
pub(crate) struct FieldTypes<'a> {
    plain: Option<&'a crate::scalar_core::RecordContext<'a>>,
    hosted: bool,
    option: Option<&'a l::TypeDeclaration>,
    vectors: Option<&'a crate::scalar_core::vectors::Intrinsics>,
    enums: Option<&'a crate::scalar_core::fieldless_enums::Enums>,
    readonly_hosts: Option<&'a BTreeMap<l::Id, crate::scalar_core::readonly_host_leaf::Leaf>>,
    getter_strings: Option<&'a crate::scalar_core::owned_text::Intrinsics>,
    context: Option<&'a crate::scalar_core::RecordContext<'a>>,
}

impl<'a> FieldTypes<'a> {
    pub(crate) fn shared(records: &'a crate::scalar_core::RecordContext<'a>) -> Self {
        Self {
            hosted: true,
            plain: None,
            option: records.option_declaration,
            vectors: Some(&records.vectors),
            enums: Some(&records.enums),
            readonly_hosts: Some(&records.readonly_host_leaves),
            getter_strings: None,
            context: Some(records),
        }
    }

    pub(crate) fn for_direct_getters(records: &'a crate::scalar_core::RecordContext<'a>) -> Self {
        Self {
            readonly_hosts: Some(&records.readonly_host_leaves),
            getter_strings: Some(&records.owned_text),
            ..Self::default()
        }
    }

    fn readonly_leaf(self, id: l::Id) -> Option<&'a crate::scalar_core::readonly_host_leaf::Leaf> {
        self.readonly_hosts?
            .get(&id)
            .filter(|leaf| self.hosted || leaf.is_text_or_bool_getter())
    }

    fn direct_getter_call(
        self,
        call: &l::CallStatement,
    ) -> Option<&'a crate::scalar_core::readonly_host_leaf::Leaf> {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        self.readonly_leaf(id)
            .filter(|leaf| leaf.is_text_or_bool_getter())
    }
}

fn shape(t: &l::Type) -> Result<Shape> {
    shaped(t, FieldTypes::default())
}

fn shaped(t: &l::Type, types: FieldTypes<'_>) -> Result<Shape> {
    if let (l::Type::Adt(adt), Some(records)) = (t, types.context)
        && let Some([ok, err]) = records.result_payloads(adt)?
    {
        let payload = |ty: &l::Type| {
            let shape = value_shape(ty, types)?;
            if matches!(
                shape,
                Shape::Unit
                    | Shape::Bool
                    | Shape::U32
                    | Shape::Usize
                    | Shape::String
                    | Shape::OptionalU32
                    | Shape::OptionalString
                    | Shape::OptionalRecord(_)
                    | Shape::Enum(_)
                    | Shape::Record(_)
            ) {
                Ok(Box::new(shape))
            } else {
                Err("storage Result requires owned value payloads".to_owned())
            }
        };
        return Ok(Shape::Result {
            ok: payload(ok.get())?,
            err: payload(err.get())?,
        });
    }
    value_shape(t, types)
}

fn value_shape(t: &l::Type, types: FieldTypes<'_>) -> Result<Shape> {
    if let (l::Type::Adt(adt), Some(option)) = (t, types.option)
        && adt.id == option.def_id
        && let Some(payload) = l::option_schema::payload(option, adt)?
    {
        return match value_shape(payload.get(), types)? {
            Shape::U32 => Ok(Shape::OptionalU32),
            Shape::String if types.context.is_some() => Ok(Shape::OptionalString),
            Shape::Record(id)
                if types
                    .context
                    .is_some_and(|records| !records.wire_records.contains(&id)) =>
            {
                Ok(Shape::OptionalRecord(id))
            }
            _ => Err(
                "storage Option requires a checked u32, owned String or nominal record shape"
                    .into(),
            ),
        };
    }
    if types.hosted && crate::scalar_core::promoted_str::shared_ref(t) {
        return Ok(Shape::Str);
    }
    if types
        .context
        .is_some_and(|records| records.owned_text.is_string(t))
        || types
            .getter_strings
            .is_some_and(|strings| strings.is_string(t))
    {
        return Ok(Shape::String);
    }
    if let Some(vectors) = types.vectors
        && let Some(element) = vectors.element(t)?
    {
        let element = shaped(element.get(), types)?;
        if !matches!(element, Shape::Bool | Shape::U32 | Shape::Record(_)) {
            return Err("mixed storage refuses this owned Vec element shape".into());
        }
        return Ok(Shape::Vector(Box::new(element)));
    }
    if let l::Type::Adt(adt) = t
        && types.enums.is_some_and(|enums| enums.is_candidate(adt))
        && adt.builtin.is_none()
        && adt.generics.values().all(Vec::is_empty)
    {
        return Ok(Shape::Enum(adt.id));
    }
    Ok(match t {
        l::Type::Scalar(l::Scalar::Bool) => Shape::Bool,
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w == "U32" => {
            Shape::U32
        }
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w)))
            if types.hosted && w == "Usize" =>
        {
            Shape::Usize
        }
        l::Type::Adt(a) if a.generics.values().all(Vec::is_empty) => {
            if a.builtin.as_deref() == Some("Tuple") {
                Shape::Unit
            } else if a.builtin.is_none() {
                Shape::Record(a.id)
            } else {
                return Err("unsupported storage-plan builtin".into());
            }
        }
        l::Type::Ref(r, t, a) => {
            let region = region(r)?;
            let access = match a {
                l::Mutability::Shared => Access::Shared,
                l::Mutability::Mut => Access::Writable,
            };
            match shaped(t.get(), types)? {
                Shape::Record(record) => Shape::Reference {
                    region,
                    record,
                    access,
                },
                Shape::OptionalU32 if access == Access::Shared => Shape::SharedOptionalU32(region),
                Shape::String if access == Access::Shared && types.hosted => {
                    Shape::SharedString(region)
                }
                Shape::Vector(element) => Shape::VectorReference {
                    region,
                    element,
                    access,
                },
                _ => return Err("storage plan refuses scalar-cell or nested references".into()),
            }
        }
        _ => return Err("storage plan requires u32/bool/unit or flat records".into()),
    })
}
fn compatible(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        (
            Shape::Reference {
                record: a,
                access: x,
                ..
            },
            Shape::Reference {
                record: b,
                access: y,
                ..
            },
        ) => a == b && x == y,
        (Shape::SharedOptionalU32(_), Shape::SharedOptionalU32(_)) => true,
        _ => a == b,
    }
}
#[derive(serde::Deserialize)]
enum PointerMetadata {
    Const(l::Untagged<MetadataConstant>),
}
#[derive(serde::Deserialize)]
struct MetadataConstant {
    ty: l::Untagged<l::Type>,
    kind: UnitConstant,
}
#[derive(serde::Deserialize)]
enum UnitConstant {
    Adt(Option<l::Id>, Vec<Value>),
}
/// Decode only the retained metadata field; types use the shared LLBC model.
pub fn validate_unit_metadata(borrow: &l::Borrow) -> Result<()> {
    let o: PointerMetadata = serde_json::from_value(borrow.ptr_metadata.clone())
        .map_err(|_| "borrow requires explicit unit pointer metadata")?;
    let PointerMetadata::Const(c) = o;
    let c = c.get();
    if !matches!(shape(c.ty.get())?, Shape::Unit)
        || !matches!(&c.kind,UnitConstant::Adt(None,fields) if fields.is_empty())
    {
        return Err("borrow metadata must be the exact unit constant".into());
    }
    Ok(())
}
fn place(
    p: &l::Place,
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
) -> Result<StoragePlace> {
    let expected = scope.shape(p.ty.get())?;
    let locals = &scope.locals;
    let mut found = match &p.kind {
        l::PlaceKind::Local(id) => StoragePlace {
            local: *id,
            dereference: false,
            fields: vec![],
            shape: locals
                .get(id)
                .cloned()
                .ok_or("unknown storage-plan local")?,
        },
        l::PlaceKind::Projection(base, l::Projection::Deref) => {
            let mut q = place(base, scope, layouts)?;
            if q.dereference || !q.fields.is_empty() {
                return Err("storage plan refuses nested dereference".into());
            }
            q.shape = match q.shape {
                Shape::Reference { record, .. } => Shape::Record(record),
                Shape::SharedOptionalU32(_) => Shape::OptionalU32,
                _ => return Err("deref requires a supported readonly or record reference".into()),
            };
            q.dereference = true;
            q
        }
        l::PlaceKind::Projection(base, l::Projection::Field(None, index)) => {
            let mut q = place(base, scope, layouts)?;
            let Shape::Record(id) = q.shape else {
                return Err("field requires a record".into());
            };
            q.shape = layouts
                .get(&id)
                .and_then(|f| f.get(*index))
                .cloned()
                .ok_or("unknown nominal field")?;
            q.fields.push(*index);
            q
        }
        _ => return Err("unsupported storage-plan projection".into()),
    };
    if found.shape != expected {
        return Err("storage-plan place annotation mismatch".into());
    }
    found.shape = expected;
    Ok(found)
}
fn operand(
    o: &l::Operand,
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    initialized: &BTreeSet<l::Id>,
) -> Result<Shape> {
    match o {
        l::Operand::Read(_) => Err("storage plan refuses const item reads".into()),
        l::Operand::Copy(p, _) | l::Operand::Move(p) => {
            let q = place(p, scope, layouts)?;
            if !initialized.contains(&q.local) {
                return Err("read of uninitialized/dead/moved local".into());
            }
            let s = q.shape;
            if matches!(s, Shape::Record(_)) {
                return Err("storage plan refuses whole-record moves or copies".into());
            }
            if matches!(s, Shape::Vector(_)) {
                return Err("storage plan requires an explicit owned Vec transfer".into());
            }
            if matches!(o, l::Operand::Copy(..)) && matches!(s, Shape::Reference { .. }) {
                return Err("storage plan requires explicit reference moves".into());
            }
            Ok(s)
        }
        l::Operand::Const(c) => match (&c.get().kind, scope.shape(c.get().ty.get())?) {
            (l::ConstantKind::Bool(_), Shape::Bool) => Ok(Shape::Bool),
            (l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)), Shape::U32)
                if w == "U32" && n.parse::<u32>().is_ok() =>
            {
                Ok(Shape::U32)
            }
            _ => Err("unsupported storage-plan constant".into()),
        },
    }
}
fn signature(d: &l::Declaration) -> Result<(Vec<Shape>, Shape)> {
    signature_with(d, FieldTypes::default())
}

fn signature_with(d: &l::Declaration, fields: FieldTypes<'_>) -> Result<(Vec<Shape>, Shape)> {
    empty_except_regions(&d.generics)?;
    let s: l::Signature =
        serde_json::from_value(d.signature.clone()).map_err(|e| format!("signature: {e}"))?;
    if s.is_unsafe != Value::Bool(false) || s.abi != Value::String("Rust".into()) || s.is_variadic {
        return Err("storage plan requires explicit safe Rust ABI".into());
    }
    Ok((
        s.inputs
            .iter()
            .map(|t| shaped(t.get(), fields))
            .collect::<Result<_>>()?,
        shaped(s.output.get(), fields)?,
    ))
}
/// Structural planning only; shared lowering additionally requires the stricter policy.
/// Success is structural readiness, not borrow checking or translation validity.
pub fn analyze(source: &l::Source, roots: &[l::Id]) -> Result<StoragePlan> {
    analyze_impl(
        source,
        roots,
        false,
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        FieldTypes::default(),
    )
}
/// Select a closed frame only for a source that calls an authenticated
/// lookup. The full frame still checks all loans, calls and releases.
pub(crate) fn has_checked_lookup(
    body: &l::StructuredBody,
    records: &crate::scalar_core::RecordContext<'_>,
) -> bool {
    body.locals.arg_count == 0
        && contains_method(&body.body, records, |leaf| {
            leaf.result == crate::scalar_core::readonly_host_leaf::Output::CheckedResult
                && leaf.arguments.len() == 2
        })
}

fn contains_method(
    block: &l::Block,
    records: &crate::scalar_core::RecordContext<'_>,
    selected: fn(&crate::scalar_core::readonly_host_leaf::Leaf) -> bool,
) -> bool {
    block
        .statements
        .iter()
        .any(|statement| match &statement.kind {
            l::StatementKind::Call(call) => {
                let l::Function::Regular(target) = &call.call.func;
                let l::FunctionKind::Fun(id) = target.kind;
                records.readonly_host_leaves.get(&id).is_some_and(selected)
            }
            l::StatementKind::Switch(choice) => choice
                .branches
                .iter()
                .any(|branch| contains_method(branch, records, selected)),
            _ => false,
        })
}

fn analyze_impl(
    source: &l::Source,
    roots: &[l::Id],
    disjoint: bool,
    private_dependencies: &BTreeSet<l::Id>,
    mixed: &BTreeMap<l::Id, usize>,
    wire_records: &BTreeSet<l::Id>,
    field_types: FieldTypes<'_>,
) -> Result<StoragePlan> {
    if source.has_errors
        || source.charon_version != "0.1.336"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected LLBC source metadata".into());
    }
    source.translated.pointer_width()?;
    if roots.is_empty() || roots.iter().collect::<BTreeSet<_>>().len() != roots.len() {
        return Err("empty or duplicate storage-plan roots".into());
    }
    let mut decls = BTreeMap::new();
    for d in source.translated.fun_decls.iter().flatten() {
        if decls.insert(d.def_id, d).is_some() {
            return Err("duplicate declaration identity".into());
        }
    }
    let mut types = BTreeMap::new();
    for d in source.translated.type_decls.iter().flatten() {
        if types.insert(d.def_id, d).is_some() {
            return Err("duplicate type identity".into());
        }
    }
    let mut layouts = BTreeMap::new();
    // Decode only reachable record layouts later, retaining unrelated source types.
    let mut queue = roots.to_vec();
    let mut plans = vec![];
    let mut visited = BTreeSet::new();
    let mut reader_calls = BTreeSet::new();
    let mut readonly_frames: BTreeSet<_> = field_types
        .context
        .into_iter()
        .flat_map(|records| records.private_field_observations.values())
        .map(|witness| witness.consumer.callee)
        .collect();
    while let Some(id) = queue.pop() {
        if !visited.insert(id) {
            continue;
        }
        if visited.len() > 256 {
            return Err("storage-plan declaration budget".into());
        }
        let d = *decls.get(&id).ok_or("missing private callee")?;
        if !d.item_meta.is_local || d.item_meta.is_extern {
            return Err("storage plan requires local definitions".into());
        }
        let (parameters, result) = signature_with(d, field_types)?;
        let checked_private = private_dependencies.contains(&id);
        let public_root = roots.contains(&id) && !checked_private;
        if checked_private
            && parameters.iter().any(|ty| {
                matches!(
                    ty,
                    Shape::Reference {
                        access: Access::Writable,
                        ..
                    }
                )
            })
        {
            return Err("checked private helper refuses writable formal references".into());
        }
        if checked_private {
            readonly_frames.insert(id);
        }
        if matches!(
            result,
            Shape::Reference { .. } | Shape::SharedOptionalU32(_) | Shape::SharedString(_)
        ) || public_root
            && parameters.iter().any(|t| {
                matches!(
                    t,
                    Shape::Reference { .. } | Shape::SharedOptionalU32(_) | Shape::SharedString(_)
                )
            })
        {
            return Err("storage plan refuses public or returned references".into());
        }
        if d.src != "Normal" {
            let self_ty = d
                .src
                .get("InherentImpl")
                .and_then(|x| x.get("self_ty"))
                .ok_or("unsupported callable source kind")?;
            let self_ty: l::Untagged<l::Type> =
                serde_json::from_value(self_ty.clone()).map_err(|_| "bad inherent Self type")?;
            let Shape::Record(self_id) = shape(self_ty.get())? else {
                return Err("inherent Self must be record".into());
            };
            if !matches!(parameters.first(),Some(Shape::Reference{record,..}) if *record==self_id) {
                return Err("inherent receiver/Self mismatch".into());
            }
        }
        let l::Body::Structured(body) =
            serde_json::from_value(d.body.clone()).map_err(|e| format!("body: {e}"))?
        else {
            return Err("requires structured body".into());
        };
        if !public_root
            && let Some(records) = field_types.context
            && crate::scalar_core::optional_records::observer::check(&body, &d.body, records)?
                .is_some()
        {
            readonly_frames.insert(id);
        }
        let owned_reader = parameters.is_empty()
            && matches!(result, Shape::Record(_))
            && field_types
                .context
                .is_some_and(|records| has_checked_lookup(&body, records));
        // A private readonly writer may have a temporary owned product
        // and a String across a checked receiver call. It is never itself
        // a public root. The frame and drop plans check each use.
        let owned_writer = checked_private
            && matches!(
                parameters.as_slice(),
                [Shape::Reference {
                    access: Access::Shared,
                    ..
                }]
            )
            && result == Shape::Unit
            && field_types
                .context
                .is_some_and(|r| contains_method(&body.body, r, |leaf| leaf.checked_text_write()));
        if owned_reader {
            readonly_frames.insert(id);
        }
        let start = mixed.get(&id).copied();
        let hosted_text = match (start, field_types.context) {
            (None, Some(records)) => HostedTextSuffix::find(source, &d.body, &body, records)?,
            _ => None,
        };
        let frame_panic = match field_types
            .context
            .filter(|_| readonly_frames.contains(&id))
            .or(field_types.plain)
        {
            Some(records) => crate::scalar_core::literal_panic::Plan::build(
                &body, source, &d.body, &decls, records,
            )?,
            None => Default::default(),
        };
        let erased_panic_locals = body
            .locals
            .locals
            .iter()
            .filter_map(|local| {
                (frame_panic.erased_local(local.index)
                    || (field_types.plain.is_some() && frame_panic.text_local(local.index)))
                .then_some(local.index)
            })
            .collect();
        let scope = split::Scope::for_body(
            &body,
            &d.body,
            start,
            wire_records,
            field_types,
            hosted_text.as_ref(),
            &erased_panic_locals,
        )
        .map_err(|failure| {
            if readonly_frames.contains(&id) {
                format!("{failure} in readonly declaration {id}")
            } else {
                failure
            }
        })?;
        let locals = &scope.locals;
        if body.locals.arg_count != parameters.len()
            || locals.get(&0) != Some(&result)
            || parameters
                .iter()
                .enumerate()
                .any(|(i, t)| !compatible(t, locals.get(&(i + 1)).unwrap_or(&Shape::Unit)))
        {
            return Err("signature/local mismatch".into());
        }
        if field_types.getter_strings.is_some() {
            // Ordinary caller planning recognizes an owned String only at the
            // original result local of an authenticated direct getter.
            let getter_results: BTreeSet<_> = scope
                .statements
                .iter()
                .filter_map(|statement| {
                    let l::StatementKind::Call(call) = &statement.kind else {
                        return None;
                    };
                    let l::PlaceKind::Local(destination) = call.dest.kind else {
                        return None;
                    };
                    field_types
                        .direct_getter_call(call)
                        .is_some_and(|leaf| {
                            leaf.result
                                == crate::scalar_core::readonly_host_leaf::Output::OwnedString
                        })
                        .then_some(destination)
                })
                .collect();
            if locals.iter().any(|(&id, shape)| {
                *shape == Shape::String
                    && ((1..=parameters.len()).contains(&id) || !getter_results.contains(&id))
            }) {
                return Err(
                    "ordinary storage String requires an authenticated getter destination".into(),
                );
            }
        }
        for s in locals.values() {
            if let Shape::Record(id)
            | Shape::OptionalRecord(id)
            | Shape::Reference { record: id, .. } = s
            {
                collect_layout(
                    *id,
                    &types,
                    &mut layouts,
                    FieldTypes {
                        getter_strings: None,
                        ..scope.field_types
                    },
                )?;
            }
        }
        let mut plan = FunctionPlan::empty(id, parameters, result);
        plan.owned_reader = owned_reader || owned_writer;
        if owned_writer {
            readonly_frame::writer::check(&body.body, &scope.locals)?;
        }
        plan.hosted_text_suffix = hosted_text;
        plan.erased_panic_locals = erased_panic_locals;
        if field_types.plain.is_some() {
            plan.plain_panic = frame_panic.clone();
        }
        if let Some(context) = field_types.context {
            if let Some(records) = context.fresh_host_records.get(&id) {
                plan.fresh_host_records.clone_from(records);
            }
            plan.record_value_result = readonly_record_result(d, &plan.parameters, &plan.result)
                || context
                    .fresh_host_records
                    .values()
                    .flatten()
                    .any(|site| site.producer == id);
        }
        if let Some(option) = scope.field_types.option {
            plan.readonly_options = readonly_option::sites(source, d, &body, option)?;
        }
        if scope
            .field_types
            .context
            .is_some_and(|context| context.bounded_vector_producer(id))
        {
            if scope.offset != 0 || public_root || !plan.record_value_result {
                return Err("bounded private Vec producer requires a closed readonly call and record result".into());
            }
            // The original-body witness owns all local loans, loop effects
            // and cleanup. Discovery and Core still validate its exact sites.
            plans.push(plan);
            continue;
        }
        if (reader_calls.contains(&id) || checked_private)
            && !public_root
            && scope.offset == 0
            && d.src == "Normal"
            && let [
                Shape::Reference {
                    record,
                    access: Access::Shared,
                    ..
                },
            ] = plan.parameters.as_slice()
            && matches!(plan.result, Shape::Record(_) | Shape::String)
            && let Some(records) = field_types.context
            && !records.wire_records.contains(record)
            && locals.values().any(|s| {
                matches!(
                    s,
                    Shape::VectorReference {
                        access: Access::Shared,
                        ..
                    }
                )
            })
            && locals.values().any(|s| {
                matches!(
                    s,
                    Shape::VectorReference {
                        access: Access::Writable,
                        ..
                    }
                )
            }) == matches!(plan.result, Shape::Record(_))
        {
            owned_traversal::check(&scope, &layouts, &decls, d, records, source)?;
            plan.owned_traversal = Some(*record);
            plan.record_value_result = matches!(plan.result, Shape::Record(_));
            plan.readonly_frame = true;
            plans.push(plan);
            continue;
        }
        if readonly_frames.contains(&id) {
            if (public_root && !owned_reader)
                || scope.offset != 0
                || plan.parameters.iter().any(|shape| {
                    matches!(
                        shape,
                        Shape::Reference {
                            access: Access::Writable,
                            ..
                        } | Shape::SharedOptionalU32(_)
                            | Shape::SharedString(_)
                    )
                })
            {
                return Err("readonly frame requires a closed private signature".into());
            }
            readonly_frame::check(&scope, &layouts, &decls, &mut plan, d, &frame_panic, &body)
                .map_err(|failure| format!("{failure} in readonly declaration {id}"))?;
            plan.readonly_frame = true;
            if matches!(plan.result, Shape::Record(_)) {
                plan.record_value_result = true;
            }
            if plan.owned_reader {
                reader_calls.extend(plan.callees.iter().copied());
            }
            readonly_frames.extend(plan.callees.iter().copied());
        } else if body
            .body
            .statements
            .iter()
            .any(|s| matches!(s.kind, l::StatementKind::Switch(_)))
            && locals
                .values()
                .all(|t| matches!(t, Shape::U32 | Shape::Bool | Shape::Unit))
        {
            crate::scalar_core::lower(d).map_err(|e| format!("scalar dependency: {e}"))?;
        } else if !readonly_flow::admits(&scope, &plan) {
            let appends = if let Some(vectors) = scope.field_types.vectors {
                projected_push::Catalog::build(source, d, vectors)?
            } else {
                projected_push::Catalog::default()
            };
            inspect(&scope, &layouts, &decls, &mut plan, disjoint, &appends)?;
        }
        if field_types
            .context
            .is_some_and(|records| records.private_field_observations.contains_key(&id))
        {
            // A renderer can call a value-only companion with no caller loan.
            // Check the companion's fresh local receiver loans as a separate
            // closed frame. No caller capability crosses this edge.
            readonly_frames.extend(plan.value_calls.iter().copied());
            queue.extend(plan.value_calls.iter().copied());
        }
        queue.extend(plan.callees.iter().copied());
        plans.push(plan);
    }
    plans.sort_by_key(|p| p.declaration);
    Ok(StoragePlan { functions: plans })
}
fn readonly_record_result(
    declaration: &l::Declaration,
    parameters: &[Shape],
    result: &Shape,
) -> bool {
    declaration.item_meta.is_local
        && !declaration.item_meta.is_extern
        && declaration.src == "Normal"
        && matches!(result, Shape::Record(_))
        && matches!(
            parameters,
            [Shape::Reference { access: Access::Shared, .. }, rest @ ..]
                if rest.iter().all(|shape| matches!(shape, Shape::U32 | Shape::Usize | Shape::Bool))
        )
}

fn collect_layout(
    root: l::Id,
    declarations: &BTreeMap<l::Id, &l::TypeDeclaration>,
    layouts: &mut BTreeMap<l::Id, Vec<Shape>>,
    field_types: FieldTypes<'_>,
) -> Result<()> {
    let mut pending = vec![(root, None)];
    let mut active = BTreeSet::new();
    while let Some((id, fields)) = pending.pop() {
        if let Some(fields) = fields {
            active.remove(&id);
            layouts.insert(id, fields);
            continue;
        }
        if layouts.contains_key(&id) {
            continue;
        }
        if !active.insert(id) {
            return Err("recursive storage record layout".into());
        }
        let declaration = declarations.get(&id).ok_or("unknown record declaration")?;
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.generics.values().any(|v| !v.is_empty())
        {
            return Err("requires local nongeneric flat record".into());
        }
        let l::RecordKind::Struct(fields) =
            serde_json::from_value(declaration.kind.clone()).map_err(|_| "requires struct")?;
        let fields = fields
            .iter()
            .map(|f| shaped(f.ty.get(), field_types))
            .collect::<Result<Vec<_>>>()?;
        let mut children = vec![];
        for field in &fields {
            match field {
                Shape::Record(child) => children.push((*child, None)),
                Shape::U32
                | Shape::Usize
                | Shape::Bool
                | Shape::String
                | Shape::OptionalU32
                | Shape::Vector(_)
                | Shape::Enum(_) => {}
                _ => return Err("storage plan refuses nested or unsupported fields".into()),
            }
        }
        pending.push((id, Some(fields)));
        pending.extend(children);
    }
    Ok(())
}

fn inspect(
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    decls: &BTreeMap<l::Id, &l::Declaration>,
    plan: &mut FunctionPlan,
    disjoint: bool,
    appends: &projected_push::Catalog,
) -> Result<BTreeSet<l::Id>> {
    let locals = &scope.locals;
    let mut initialized = scope.inputs.clone();
    let mut promoted_text = BTreeSet::new();
    let mut references: BTreeMap<l::Id, StoragePlace> = BTreeMap::new();
    let mut pending = None;
    let mut returned = false;
    for (position, s) in (scope.offset..).zip(scope.statements) {
        let text_suffix = plan.hosted_text_suffix.as_ref();
        if text_suffix.is_some_and(|proof| proof.ignored.contains(&position)) {
            continue;
        }
        if returned {
            return Err("statement after return".into());
        }
        if plan.panic_site(&s.kind) {
            if pending.is_some() {
                return Err("panic cannot interrupt a storage reservation".into());
            }
            returned = matches!(s.kind, l::StatementKind::Panic(_));
            continue;
        }
        if plan
            .readonly_options
            .iter()
            .any(|site| site.reservation == position || site.reborrow == position)
        {
            let l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow)) = &s.kind else {
                return Err("missing original readonly Option loan".into());
            };
            let destination = place(destination, scope, layouts)?;
            let source = place(&borrow.place, scope, layouts)?;
            if pending.is_some()
                || !matches!(destination.shape, Shape::SharedOptionalU32(_))
                || source.shape != Shape::OptionalU32
                || !initialized.contains(&source.local)
                || !initialized.insert(destination.local)
            {
                return Err(
                    "readonly Option requires a live checked source and fresh local loan".into(),
                );
            }
            continue;
        }
        if let Some(site) = appends.at_reservation(position) {
            if pending.is_some()
                || !initialized.contains(&site.owner)
                || initialized.contains(&site.loan)
                || locals.get(&site.owner) != Some(&Shape::Record(site.owner_type))
                || !matches!(locals.get(&site.loan), Some(Shape::VectorReference {
                    access: Access::Writable, element, ..
                }) if layouts.get(&site.owner_type).and_then(|fields| fields.get(site.field))
                    == Some(&Shape::Vector(element.clone())))
            {
                return Err(
                    "projected Vec reservation requires a live private owner and fresh loan".into(),
                );
            }
            plan.storage_locals.insert(site.owner);
            plan.vector_appends.push(VectorAppendSite {
                reservation: position,
                call: site.call.position,
                call_statement_id: site.call.statement_id,
                loan: site.loan,
                owner: site.owner,
                max_len_before: None,
            });
            initialized.insert(site.loan);
            continue;
        }
        if let Some(site) = appends.at_call(position) {
            let element = place(&site.element, scope, layouts)?;
            let destination = place(&site.destination, scope, layouts)?;
            if pending.is_some()
                || !initialized.contains(&site.owner)
                || !initialized.remove(&site.loan)
                || !initialized.remove(&element.local)
                || plan.storage_locals.contains(&element.local)
                || !initialized.insert(destination.local)
                || !matches!(layouts[&site.owner_type].get(site.field),
                    Some(Shape::Vector(expected)) if **expected == element.shape)
                || destination.shape != Shape::Unit
            {
                return Err(
                    "projected Vec activation requires a live loan and fresh moved element".into(),
                );
            }
            continue;
        }
        match &s.kind {
            l::StatementKind::StorageLive(id) => {
                if pending.is_some()
                    && !matches!(locals.get(id), Some(Shape::U32 | Shape::Bool))
                    && !text_suffix.is_some_and(|proof| proof.enum_live == position)
                    && !(disjoint
                        && matches!(
                            locals.get(id),
                            Some(Shape::Reference {
                                access: Access::Shared,
                                ..
                            })
                        ))
                {
                    return Err("non-scalar storage change during reservation".into());
                }
                if !locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                if scope.field_types.getter_strings.is_some()
                    && locals.get(id) == Some(&Shape::String)
                    && initialized.contains(id)
                {
                    return Err("cannot renew a live owned String getter result".into());
                }
                initialized.remove(id);
                references.remove(id);
                promoted_text.remove(id);
            }
            l::StatementKind::StorageDead(id) => {
                if !locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                if pending.is_some() && !matches!(locals.get(id), Some(Shape::U32 | Shape::Bool)) {
                    return Err("two-phase borrow died before call".into());
                }
                if scope.field_types.getter_strings.is_some()
                    && locals.get(id) == Some(&Shape::String)
                    && initialized.contains(id)
                {
                    return Err("cannot end storage for a live owned String getter result".into());
                }
                initialized.remove(id);
                references.remove(id);
                promoted_text.remove(id);
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) => {
                let q = place(p, scope, layouts)?;
                if !initialized.contains(&q.local) {
                    return Err("fake read of uninitialized local".into());
                }
                if pending.is_some()
                    && (q.dereference
                        || !q.fields.is_empty()
                        || !matches!(q.shape, Shape::Bool | Shape::U32))
                {
                    return Err("non-inert fake read during reservation".into());
                }
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(_))
                if scope.fallthrough && fresh_arm::is_loan(plan, dest) => {}
            l::StatementKind::Assign(dest, l::Rvalue::Ref(b))
                if scope.field_types.hosted
                    && crate::scalar_core::promoted_str::is_str(b.place.ty.get()) =>
            {
                let dst = place(dest, scope, layouts)?;
                if pending.is_some()
                    || dst.dereference
                    || !dst.fields.is_empty()
                    || dst.shape != Shape::Str
                {
                    return Err("mixed storage string loan requires an unreserved local".into());
                }
                // Normal scalar lowering checks the exact promoted literal or
                // reborrow (including source identity and pointer metadata).
                promoted_text.remove(&dst.local);
                if matches!(b.place.kind, l::PlaceKind::Global(_)) {
                    promoted_text.insert(dst.local);
                } else {
                    let base = crate::scalar_core::promoted_str::reborrow(b)?;
                    if !initialized.contains(&place(base, scope, layouts)?.local) {
                        return Err("mixed storage string reborrow requires a live source".into());
                    }
                }
                initialized.insert(dst.local);
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(b)) => {
                if pending.is_some() && !(disjoint && matches!(b.kind, l::BorrowKind::Shared)) {
                    return Err("competing borrow during two-phase reservation".into());
                }
                validate_unit_metadata(b)?;
                let dst = place(dest, scope, layouts)?;
                let src = place(&b.place, scope, layouts)?;
                if dst.dereference || !dst.fields.is_empty() {
                    return Err("requires whole flat record borrow/local destination".into());
                }
                let inherited_readonly = scope.field_types.hosted
                    && matches!(b.kind, l::BorrowKind::Shared)
                    && src.dereference
                    && matches!(
                        locals.get(&src.local),
                        Some(Shape::Reference {
                            access: Access::Shared,
                            ..
                        })
                    );
                if !src.fields.is_empty()
                    && !matches!(b.kind, l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut)
                    && !inherited_readonly
                {
                    return Err("projected storage borrow requires writable access".into());
                }
                let Shape::Reference { record, access, .. } = dst.shape else {
                    return Err("borrow destination must be reference".into());
                };
                if src.shape != Shape::Record(record) {
                    return Err("borrow pointee mismatch".into());
                }
                let two_phase = matches!(b.kind, l::BorrowKind::TwoPhaseMut);
                match b.kind {
                    l::BorrowKind::Shared if access == Access::Shared => {}
                    l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut
                        if access == Access::Writable => {}
                    _ => return Err("borrow kind/access mismatch".into()),
                }
                if src.dereference {
                    let Some(Shape::Reference { access: source, .. }) = locals.get(&src.local)
                    else {
                        return Err("bad reference origin".into());
                    };
                    if access == Access::Writable && *source != Access::Writable {
                        return Err("cannot upgrade shared borrow".into());
                    }
                    if !initialized.contains(&src.local) {
                        return Err("reborrow requires initialized reference".into());
                    }
                } else {
                    if src.local == 0
                        || src.local <= plan.parameters.len()
                        || !initialized.contains(&src.local)
                    {
                        return Err("borrow requires initialized owned local".into());
                    }
                    if plan.readonly_payloads.contains(&src.local) {
                        if access != Access::Shared || !src.fields.is_empty() {
                            return Err(
                                "owned Option payload admits only its checked shared loan".into()
                            );
                        }
                    } else {
                        plan.storage_locals.insert(src.local);
                    }
                }
                if two_phase {
                    pending = Some(dst.local);
                }
                references.insert(dst.local, src.clone());
                initialized.insert(dst.local);
                plan.borrows.push(BorrowSite {
                    statement: position,
                    destination: dst.local,
                    place: src,
                    two_phase,
                });
            }
            l::StatementKind::Assign(dest, r) => {
                let dst = place(dest, scope, layouts)?;
                promoted_text.remove(&dst.local);
                if (dst.dereference || !dst.fields.is_empty()) && !initialized.contains(&dst.local)
                {
                    return Err("write through uninitialized/dead/moved base".into());
                }
                if matches!(dst.shape, Shape::Reference { .. }) {
                    return Err("reference assignment requires explicit borrow".into());
                }
                if pending.is_some()
                    && (dst.dereference
                        || !dst.fields.is_empty()
                        || !matches!(r, l::Rvalue::Use(..))
                        || (!matches!(dst.shape, Shape::Bool | Shape::U32)
                            && !text_suffix.is_some_and(|proof| proof.enum_copy == position)))
                {
                    return Err("effect during two-phase reservation".into());
                }
                if pending.is_some() {
                    let l::Rvalue::Use(o, _) = r else {
                        return Err("reservation allows only scalar Use".into());
                    };
                    if let l::Operand::Move(p) | l::Operand::Copy(p, _) = o
                        && !matches!(p.kind, l::PlaceKind::Local(_))
                    {
                        return Err(
                            "reservation allows only local/constant scalar preparation".into()
                        );
                    }
                }
                let actual = match r {
                    l::Rvalue::Use(l::Operand::Move(source), mode)
                        if scope.field_types.hosted
                            && matches!(dst.shape, Shape::OptionalRecord(_)) =>
                    {
                        let value = place(source, scope, layouts)?;
                        if pending.is_some()
                            || mode != "Yes"
                            || dst.dereference
                            || !dst.fields.is_empty()
                            || value.dereference
                            || !value.fields.is_empty()
                            || dst.local == value.local
                            || value.shape != dst.shape
                            || initialized.contains(&dst.local)
                            || !initialized.remove(&value.local)
                        {
                            return Err("private Option move requires a live source and a vacant nominal local".into());
                        }
                        value.shape
                    }
                    l::Rvalue::Use(l::Operand::Move(source), mode)
                        if scope.offset != 0
                            && matches!(dest.kind, l::PlaceKind::Local(0))
                            && matches!(dst.shape, Shape::Record(_))
                            && matches!(source.kind, l::PlaceKind::Local(id)
                                if plan.storage_locals.contains(&id)) =>
                    {
                        let value = place(source, scope, layouts)?;
                        let (earlier, terminal) =
                            scope.statements.split_at(position - scope.offset);
                        // A forged lifetime reset cannot make a previously
                        // assigned return slot a fresh terminal destination.
                        let has_prior_return_write = earlier.iter().any(|statement| {
                            matches!(&statement.kind, l::StatementKind::Assign(place, _)
                                if matches!(place.kind, l::PlaceKind::Local(0)))
                        });
                        if mode != "Yes"
                            || has_prior_return_write
                            || !matches!((source.ty.get(), dest.ty.get()),
                                (l::Type::Adt(source), l::Type::Adt(destination))
                                if source == destination)
                            || value.shape != plan.result
                            || initialized.contains(&0)
                            || !initialized.remove(&value.local)
                        {
                            return Err("owned storage return requires an initialized matching owner and a fresh return slot".into());
                        }
                        let Some((last, markers)) = terminal[1..].split_last() else {
                            return Err("owned storage move must end in a terminal return".into());
                        };
                        let mut dropped = BTreeSet::new();
                        let mut dead = BTreeSet::new();
                        let valid_epilogue =
                            markers.iter().all(|statement| match &statement.kind {
                                l::StatementKind::StorageDead(id) => {
                                    *id != 0 && locals.contains_key(id) && dead.insert(*id)
                                }
                                l::StatementKind::Drop {
                                    place,
                                    fn_ptr,
                                    kind,
                                    on_unwind,
                                } if kind == "Conditional"
                                    && fn_ptr.is_object()
                                    && on_unwind.is_object() =>
                                {
                                    let l::PlaceKind::Local(id) = place.kind else {
                                        return false;
                                    };
                                    id != 0
                                        && matches!(locals.get(&id), Some(Shape::Record(_)))
                                        && !initialized.contains(&id)
                                        && !dead.contains(&id)
                                        && dropped.insert(id)
                                }
                                _ => false,
                            });
                        if !matches!(last.kind, l::StatementKind::Return) || !valid_epilogue {
                            return Err("owned storage move must end in a terminal return".into());
                        }
                        plan.owned_return = Some(OwnedReturn {
                            statement: position,
                            owner: value.local,
                        });
                        value.shape
                    }
                    l::Rvalue::Use(l::Operand::Move(source), mode)
                        if scope.offset != 0 && matches!(dst.shape, Shape::Record(_)) =>
                    {
                        let value = place(source, scope, layouts)?;
                        if mode != "Yes"
                            || value.dereference
                            || !value.fields.is_empty()
                            || value.local == 0
                            || value.local <= plan.parameters.len()
                            || dst.dereference
                            || !dst.fields.is_empty()
                            || plan.storage_locals.contains(&value.local)
                            || plan.storage_locals.contains(&dst.local)
                            || initialized.contains(&dst.local)
                            || !initialized.remove(&value.local)
                        {
                            return Err("mixed storage record move requires an initialized unborrowed source and fresh local destination".into());
                        }
                        value.shape
                    }
                    l::Rvalue::Use(o, _) => operand(o, scope, layouts, &initialized)?,
                    l::Rvalue::BinaryOp(op, a, b) => {
                        let a = operand(a, scope, layouts, &initialized)?;
                        let b = operand(b, scope, layouts, &initialized)?;
                        if a != b || !matches!(a, Shape::U32 | Shape::Bool) {
                            return Err("binary operand mismatch".into());
                        }
                        match op {
                            l::BinaryOp::Eq | l::BinaryOp::Ne => Shape::Bool,
                            l::BinaryOp::Lt | l::BinaryOp::Gt if a == Shape::U32 => Shape::Bool,
                            l::BinaryOp::Add(l::Overflow::Panic)
                            | l::BinaryOp::Sub(l::Overflow::Panic)
                                if a == Shape::U32 =>
                            {
                                Shape::U32
                            }
                            _ => return Err("unsupported planned binary operation".into()),
                        }
                    }
                    l::Rvalue::Aggregate(l::Aggregate::Adt(a, Some(tag), None), args)
                        if matches!(dst.shape, Shape::OptionalU32) =>
                    {
                        use crate::option_bindings::{NONE_TAG, SOME_TAG};
                        let ty = l::Type::Adt(l::Adt {
                            id: a.id,
                            builtin: a.builtin.clone(),
                            generics: a.generics.clone(),
                        });
                        if scope.shape(&ty)? != dst.shape {
                            return Err("storage optional constructor identity mismatch".into());
                        }
                        match (*tag, args.as_slice()) {
                            (NONE_TAG, []) => {}
                            (SOME_TAG, [scalar])
                                if operand(scalar, scope, layouts, &initialized)? == Shape::U32 => {
                            }
                            _ => {
                                return Err(
                                    "storage optional constructor variant or payload mismatch"
                                        .into(),
                                );
                            }
                        }
                        Shape::OptionalU32
                    }
                    l::Rvalue::Aggregate(l::Aggregate::Adt(a, Some(variant), None), args)
                        if let Some(enums) = scope.field_types.enums
                            && dst.shape == Shape::Enum(a.id)
                            && enums.is_candidate(a) =>
                    {
                        if !args.is_empty() {
                            return Err("mixed storage fieldless enum has operands".into());
                        }
                        enums.constructor_tag(a, *variant)?;
                        Shape::Enum(a.id)
                    }
                    l::Rvalue::Aggregate(l::Aggregate::Adt(a, None, None), args) => {
                        if pending.is_some()
                            || dst.dereference
                            || !dst.fields.is_empty()
                            || plan.storage_locals.contains(&dst.local)
                        {
                            return Err(
                                "record replacement after borrow or during reservation".into()
                            );
                        }
                        let ty = shape(&l::Type::Adt(l::Adt {
                            id: a.id,
                            generics: a.generics.clone(),
                            builtin: a.builtin.clone(),
                        }))?;
                        let fields = match ty {
                            Shape::Unit => &[][..],
                            Shape::Record(id) => {
                                layouts.get(&id).ok_or("unknown aggregate")?.as_slice()
                            }
                            _ => return Err("bad aggregate".into()),
                        };
                        if args.len() != fields.len() {
                            return Err("aggregate arity mismatch".into());
                        }
                        for (a, t) in args.iter().zip(fields) {
                            if matches!(t, Shape::Record(_) | Shape::Vector(_)) {
                                let l::Operand::Move(p) = a else {
                                    return Err(
                                        "nested record construction requires a local record move"
                                            .into(),
                                    );
                                };
                                let source = place(p, scope, layouts)?;
                                if source.dereference
                                    || !source.fields.is_empty()
                                    || source.local == 0
                                    || source.local <= plan.parameters.len()
                                    || source.local == dst.local
                                    || plan.storage_locals.contains(&source.local)
                                    || !initialized.remove(&source.local)
                                {
                                    return Err("nested record move requires an initialized unborrowed temporary".into());
                                }
                                if source.shape != *t {
                                    return Err("aggregate field mismatch".into());
                                }
                            } else if operand(a, scope, layouts, &initialized)? != *t {
                                return Err("aggregate field mismatch".into());
                            }
                        }
                        ty
                    }
                    _ => return Err("unsupported storage-plan rvalue".into()),
                };
                if actual != dst.shape {
                    return Err("assignment shape mismatch".into());
                }
                if dst.dereference
                    && matches!(
                        locals.get(&dst.local),
                        Some(Shape::Reference {
                            access: Access::Shared,
                            ..
                        })
                    )
                {
                    return Err("write through shared reference".into());
                }
                initialized.insert(dst.local);
            }
            l::StatementKind::Call(call) => {
                if scope.fallthrough
                    && let Some(witness) = fresh_arm::consumer(plan, call)
                {
                    let destination = place(&call.dest, scope, layouts)?;
                    if pending.is_some()
                        || !initialized.contains(&witness.owner)
                        || !initialized.contains(&witness.key)
                        || destination.shape != Shape::Unit
                        || destination.dereference
                        || !destination.fields.is_empty()
                        || !initialized.insert(destination.local)
                    {
                        return Err(
                            "fresh readonly host write requires the original live record and key"
                                .into(),
                        );
                    }
                    continue;
                }
                if let Some(vectors) = scope.field_types.vectors
                    && vectors.matches_new_call(call)?
                {
                    let destination = place(&call.dest, scope, layouts)?;
                    if pending.is_some()
                        || destination.dereference
                        || !destination.fields.is_empty()
                        || !matches!(destination.shape, Shape::Vector(_))
                        || !initialized.insert(destination.local)
                    {
                        return Err("Vec::new in mixed storage requires a fresh local outside a reservation".into());
                    }
                    // The ordinary scalar Core discovery still checks the
                    // original constructor and its unreachable cleanup.
                    continue;
                }
                if call.call.safety != Value::String("Inherit".into()) {
                    return Err("call requires explicit inherited safety".into());
                }
                let l::Function::Regular(f) = &call.call.func;
                empty_except_regions(&f.generics)?;
                let l::FunctionKind::Fun(id) = f.kind;
                let d = decls.get(&id).ok_or("missing private callee")?;
                let text_only = scope.field_types.hosted
                    && crate::scalar_core::text_calls::describe(d)
                        .transpose()?
                        .is_some();
                let leaf = scope.field_types.readonly_leaf(id);
                let readonly_host = leaf.is_some();
                let hosted_signature = (scope.field_types.hosted || readonly_host)
                    .then(|| signature_with(d, scope.field_types))
                    .transpose()?;
                let enum_only = hosted_signature.as_ref().is_some_and(|(inputs, result)| {
                    d.item_meta.is_local
                        && !d.item_meta.is_extern
                        && d.generics.values().all(Vec::is_empty)
                        && inputs.iter().any(|shape| matches!(shape, Shape::Enum(_)))
                        && inputs.iter().all(|shape| {
                            matches!(
                                shape,
                                Shape::Enum(_) | Shape::U32 | Shape::Bool | Shape::Unit
                            )
                        })
                        && matches!(result, Shape::U32 | Shape::Bool | Shape::Unit)
                });
                let optional_call = d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && d.src == "Normal"
                    && hosted_signature.as_ref().is_some_and(|(inputs, result)| {
                        inputs
                            .iter()
                            .any(|shape| matches!(shape, Shape::OptionalRecord(_)))
                            && inputs.iter().all(|shape| {
                                matches!(
                                    shape,
                                    Shape::OptionalRecord(_)
                                        | Shape::U32
                                        | Shape::Bool
                                        | Shape::Unit
                                )
                            })
                            && matches!(
                                result,
                                Shape::U32 | Shape::Bool | Shape::Unit | Shape::OptionalRecord(_)
                            )
                    });
                if let Some(position) = leaf.and_then(|leaf| leaf.static_text_argument) {
                    let Some(l::Operand::Move(argument)) = call.call.args.get(position) else {
                        return Err("readonly host static text must move a promoted string".into());
                    };
                    if !matches!(argument.kind, l::PlaceKind::Local(local) if promoted_text.remove(&local))
                    {
                        return Err("readonly host static text must move a promoted string".into());
                    }
                }
                let captures_option = plan
                    .readonly_options
                    .iter()
                    .any(|site| site.call == position);
                let witnessed_text_setter = text_suffix.is_some_and(|proof| proof.call == position);
                let fresh_producer = scope.fallthrough && fresh_arm::producer(plan, call);
                let readonly_product = pending.is_none()
                    && hosted_signature
                        .as_ref()
                        .is_some_and(|(inputs, output)| readonly_record_result(d, inputs, output));
                let (args, result) = if text_only
                    || enum_only
                    || readonly_host
                    || captures_option
                    || witnessed_text_setter
                    || readonly_product
                    || optional_call
                {
                    hosted_signature.ok_or("call requires a checked hosted signature")?
                } else {
                    signature(d)?
                };
                if args.len() != call.call.args.len() {
                    return Err("private call arity mismatch".into());
                }
                let mut consumed = BTreeSet::new();
                for (a, t) in call.call.args.iter().zip(args) {
                    if !compatible(&operand(a, scope, layouts, &initialized)?, &t) {
                        return Err("private call argument mismatch".into());
                    }
                    if let l::Operand::Move(p) = a {
                        let q = place(p, scope, layouts)?;
                        if matches!(
                            q.shape,
                            Shape::Reference { .. }
                                | Shape::SharedOptionalU32(_)
                                | Shape::SharedString(_)
                        ) || enum_only && matches!(q.shape, Shape::Enum(_))
                            || optional_call && matches!(q.shape, Shape::OptionalRecord(_))
                        {
                            if q.dereference
                                || !q.fields.is_empty()
                                || !initialized.contains(&q.local)
                            {
                                return Err("uninitialized call reference".into());
                            }
                            if !consumed.insert(q.local) {
                                return Err("duplicate reference move".into());
                            }
                        }
                    }
                }
                if pending.is_some_and(|id| !consumed.contains(&id)) {
                    return Err("reserved borrow not consumed by immediate call".into());
                }
                let destination = place(&call.dest, scope, layouts)?;
                // A zero-input product producer cannot borrow anything
                // from this frame. Admit its result only into the fresh
                // owner of an already witnessed private traversal. Its body,
                // result type and complete call graph still undergo normal
                // source checking and the private-vector domain check.
                let private_owner = pending.is_none()
                    && references.is_empty()
                    && d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && !d.item_meta.attr_info.public
                    && d.src == "Normal"
                    && call.call.args.is_empty()
                    && scope
                        .field_types
                        .context
                        .filter(|records| {
                            records
                                .private_row_producers
                                .contains_key(&std::ptr::from_ref(&d.body))
                        })
                        .and_then(|records| {
                            records.private_field_observations.get(&plan.declaration)
                        })
                        .is_some_and(|witness| {
                            position < witness.field.traversal
                                && destination.local == witness.field.owner
                                && result == Shape::Record(witness.owner_type)
                        });
                let string_getter = destination.shape == Shape::String
                    && leaf.is_some_and(|leaf| {
                        leaf.result == crate::scalar_core::readonly_host_leaf::Output::OwnedString
                    });
                if string_getter && scope.field_types.getter_strings.is_some() {
                    let live = scope.statements[..position - scope.offset]
                        .iter()
                        .rev()
                        .find_map(|statement| match statement.kind {
                            l::StatementKind::StorageLive(id) if id == destination.local => {
                                Some(true)
                            }
                            l::StatementKind::StorageDead(id) if id == destination.local => {
                                Some(false)
                            }
                            _ => None,
                        });
                    if live != Some(true) || initialized.contains(&destination.local) {
                        return Err("owned String getter requires a vacant live local".into());
                    }
                }
                let owned_result = ((text_only
                    || readonly_host
                    || fresh_producer
                    || readonly_product
                    || private_owner)
                    && matches!(destination.shape, Shape::Record(_)))
                    || ((readonly_host || optional_call)
                        && matches!(destination.shape, Shape::OptionalRecord(_)))
                    || string_getter;
                if destination.dereference
                    || !destination.fields.is_empty()
                    || !(matches!(destination.shape, Shape::U32 | Shape::Bool | Shape::Unit)
                        || owned_result && !initialized.contains(&destination.local))
                {
                    return Err("call destination requires scalar/unit local".into());
                }
                if matches!(
                    result,
                    Shape::Reference { .. } | Shape::SharedOptionalU32(_) | Shape::SharedString(_)
                ) || destination.shape != result
                {
                    return Err("private call result mismatch".into());
                }
                let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
                    return Err("missing unwind resume".into());
                };
                let checked_inventory = prefix.iter().all(|statement| match &statement.kind {
                    l::StatementKind::StorageDead(id) => {
                        locals.contains_key(id)
                            || plan.plain_panic.erased_local(*id)
                            || plan.plain_panic.text_local(*id)
                    }
                    l::StatementKind::Drop { place, .. } if scope.field_types.hosted => {
                        matches!(place.kind, l::PlaceKind::Local(id) if locals.contains_key(&id))
                    }
                    _ => false,
                });
                if !witnessed_text_setter
                    && (!matches!(last.kind, l::StatementKind::UnwindResume) || !checked_inventory)
                {
                    return Err("nontrivial unwind effects".into());
                }
                // A direct generated Drop is only an inventory here. The
                // reservation pass resolves its live owner, then scalar Core
                // independently checks the generated drop and unwind.
                for id in consumed {
                    references.remove(&id);
                    initialized.remove(&id);
                }
                initialized.insert(destination.local);
                pending = None;
                // Value-only helpers cannot see storage loans. The closed
                // unit still discovers and validates their source bodies.
                if text_only || enum_only {
                    plan.value_calls.insert(id);
                } else if !readonly_host && !private_owner {
                    plan.callees.insert(id);
                }
            }
            l::StatementKind::Drop { place, .. }
                if scope.fallthrough && fresh_arm::is_drop(plan, place) =>
            {
                let l::PlaceKind::Local(owner) = place.kind else {
                    return Err("fresh host drop requires its owned local".into());
                };
                if !initialized.remove(&owner) || pending.is_some() {
                    return Err(
                        "fresh host drop requires a live owner without a writable loan".into(),
                    );
                }
            }
            l::StatementKind::Drop { place, .. }
                if plan.record_value_result
                    && pending.is_none()
                    && matches!(place.kind, l::PlaceKind::Local(id)
                        if !initialized.contains(&id) && !plan.storage_locals.contains(&id)
                            && matches!(locals.get(&id), Some(Shape::Vector(_)))) =>
            {
                // The typed source lowering still witnesses the exact
                // producer move and verifies the original destructor edge.
            }
            l::StatementKind::Drop { place, .. }
                if plan
                    .owned_return
                    .is_some_and(|exit| exit.statement < position)
                    && matches!(place.kind, l::PlaceKind::Local(id)
                        if !initialized.contains(&id)) =>
            {
                // The epilogue shape above admits only vacated local candidates.
                // Scalar lowering independently checks each original drop edge.
            }
            l::StatementKind::Drop { place, .. }
                if scope.field_types.hosted
                    && pending.is_none()
                    && matches!(place.kind, l::PlaceKind::Local(id)
                        if plan.storage_locals.contains(&id) && initialized.remove(&id)
                        && matches!(locals.get(&id), Some(Shape::Record(_)))) =>
            {
                // The ordered source pass checks the owner and absence of
                // loans, and lowering must separately prove silent drop glue.
            }
            l::StatementKind::Drop { place, .. }
                if scope.offset != 0
                    && matches!(place.kind, l::PlaceKind::Local(id)
                        if !initialized.contains(&id) && !plan.storage_locals.contains(&id)
                        && matches!(locals.get(&id), Some(Shape::Record(_) | Shape::Vector(_)))) =>
            {
                // The original drop and unwind still need a separate checked
                // vacancy witness in scalar Core discovery and lowering.
            }
            l::StatementKind::Switch(switch)
                if scope.field_types.plain.is_some()
                    && !scope.fallthrough
                    && pending.is_none()
                    && references.is_empty() =>
            {
                initialized =
                    scalar_exits::check(scope, layouts, decls, plan, switch, &initialized)?;
            }
            l::StatementKind::Switch(switch)
                if pending.is_none() && conditional::value_only(scope, switch) =>
            {
                let l::Scrutinee::Value(subject) = &switch.data.scrutinee else {
                    return Err("value storage branch requires a Bool subject".into());
                };
                if operand(subject, scope, layouts, &initialized)? != Shape::Bool {
                    return Err("value storage branch requires a Bool subject".into());
                }
                crate::scalar_core::validate_bool_switch(switch)?;
                let [first, second] = switch.branches.as_slice() else {
                    return Err("value storage branch requires two arms".into());
                };
                let mut inspect_arm = |arm| {
                    inspect(
                        &conditional::scoped(scope, arm, initialized.clone()),
                        layouts,
                        decls,
                        plan,
                        disjoint,
                        &projected_push::Catalog::default(),
                    )
                };
                let mut joined = inspect_arm(first)?;
                let other = inspect_arm(second)?;
                joined.retain(|local| other.contains(local));
                initialized = joined;
                promoted_text.retain(|local| !conditional::retires_promotion(switch, *local));
            }
            l::StatementKind::Switch(switch)
                if conditional::candidate(scope, plan)
                    && pending.is_none()
                    && references.is_empty() =>
            {
                let l::Scrutinee::Value(subject) = &switch.data.scrutinee else {
                    return Err("readonly conditional requires a Bool switch".into());
                };
                if operand(subject, scope, layouts, &initialized)? != Shape::Bool {
                    return Err("readonly conditional requires a Bool switch".into());
                }
                for arm in conditional::arms(scope, plan, switch, &initialized)? {
                    let mut branch = FunctionPlan::empty(
                        plan.declaration,
                        plan.parameters.clone(),
                        plan.result.clone(),
                    );
                    branch
                        .fresh_host_records
                        .clone_from(&plan.fresh_host_records);
                    inspect(
                        &arm,
                        layouts,
                        decls,
                        &mut branch,
                        disjoint,
                        &projected_push::Catalog::default(),
                    )?;
                    plan.callees.extend(branch.callees);
                    plan.value_calls.extend(branch.value_calls);
                }
            }
            l::StatementKind::Loop(body) if scope.field_types.hosted && !scope.fallthrough => {
                if pending.is_some() || !references.is_empty() {
                    return Err("private readonly loop cannot cross a live loan".into());
                }
                let effects = scope
                    .field_types
                    .context
                    .and_then(|records| records.private_field_observations.get(&plan.declaration))
                    .filter(|witness| witness.field.traversal == position)
                    .map(|witness| {
                        readonly_loop_effects::check(
                            scope,
                            layouts,
                            decls,
                            body,
                            &initialized,
                            witness,
                        )
                    })
                    .transpose()?;
                if effects.is_none()
                    && readonly_option_loop::check(body, scope, layouts, decls, plan, &initialized)?
                {
                    plan.readonly_loops.insert(position);
                    continue;
                }
                readonly_flow::local_loop(body, scope, &initialized, effects.as_ref())?;
                if let Some(effects) = effects {
                    plan.callees.insert(effects.callee);
                    plan.storage_locals.extend(effects.storage);
                }
                plan.readonly_loops.insert(position);
            }
            l::StatementKind::Return => {
                if pending.is_some() {
                    return Err("unconsumed two-phase borrow".into());
                }
                if !initialized.contains(&0) {
                    return Err("return value uninitialized".into());
                }
                returned = true;
            }
            _ => return Err("storage plan refuses drop/loop or unsupported effect".into()),
        }
    }
    if pending.is_some() {
        return Err("unfinished two-phase reservation".into());
    }
    if !returned && !scope.fallthrough {
        return Err("straight-line storage plan requires return".into());
    }
    Ok(initialized)
}

/// Admission policy layered on the retained structural planner. One inherited
/// writable capability is suspended by explicit loans until its known closed
/// call; one fresh disjoint local readonly argument may be prepared alongside it.
/// No public references, arbitrary aliases, callbacks or reentrant calls.
pub(crate) fn analyze_for_lowering(
    source: &l::Source,
    roots: &[l::Id],
    records: &crate::scalar_core::RecordContext<'_>,
) -> Result<StoragePlan> {
    analyze_for_lowering_with_suffixes(
        source,
        roots,
        &BTreeMap::new(),
        &BTreeSet::new(),
        FieldTypes {
            plain: Some(records),
            ..FieldTypes::default()
        },
        &BTreeSet::new(),
    )
}

pub(crate) fn analyze_for_lowering_with_suffixes(
    source: &l::Source,
    roots: &[l::Id],
    mixed: &BTreeMap<l::Id, usize>,
    wire_records: &BTreeSet<l::Id>,
    field_types: FieldTypes<'_>,
    private_dependencies: &BTreeSet<l::Id>,
) -> Result<StoragePlan> {
    let mut plan = analyze_impl(
        source,
        roots,
        true,
        private_dependencies,
        mixed,
        wire_records,
        field_types,
    )?;
    let declarations: BTreeMap<_, _> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    let types: BTreeMap<_, _> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    for function in &mut plan.functions {
        let declaration = declarations[&function.declaration];
        let references: Vec<_> = function
            .parameters
            .iter()
            .filter(|s| matches!(s, Shape::Reference { .. } | Shape::SharedOptionalU32(_)))
            .collect();
        reservation::check_parameters(function, field_types.hosted)?;
        let regions = if function.readonly_frame {
            let header: l::Signature = serde_json::from_value(declaration.signature.clone())
                .map_err(|error| format!("readonly signature: {error}"))?;
            header
                .inputs
                .iter()
                .filter(|ty| matches!(ty.get(), l::Type::Ref(region, _, _) if region != "Static"))
                .count()
        } else {
            references.len()
        };
        check_region_binders(declaration, regions)?;
        check_inherent_identity(declaration, &types)?;
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|e| e.to_string())?
        else {
            return Err("storage admission requires structured body".into());
        };
        let count = declaration.body["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or("storage admission requires body region metadata")?;
        let scope = split::Scope::for_body(
            &body,
            &declaration.body,
            mixed.get(&function.declaration).copied(),
            wire_records,
            field_types,
            function.hosted_text_suffix.as_ref(),
            &function.erased_panic_locals,
        )?;
        for local in &body.locals.locals {
            if scope.locals.contains_key(&local.index)
                && let l::Type::Ref(region, _, _) = local.ty.get()
                && (!matches!(region.as_object(),Some(o) if o.len()==1)
                    || region["Body"].as_u64().is_none_or(|n| n >= count))
            {
                return Err("storage local region is unknown or out of scope".into());
            }
        }
        if !function.readonly_frame
            && !field_types
                .context
                .is_some_and(|context| context.bounded_vector_producer(function.declaration))
            && !readonly_flow::admits(&scope, function)
        {
            reservation::check(function, &scope, count, &declarations)?;
        }
    }
    fn visit(
        id: l::Id,
        functions: &BTreeMap<l::Id, &FunctionPlan>,
        active: &mut BTreeSet<l::Id>,
        done: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        if done.contains(&id) {
            return Ok(());
        }
        if !active.insert(id) {
            return Err("storage admission refuses recursive capability calls".into());
        }
        for callee in &functions[&id].callees {
            visit(*callee, functions, active, done)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    let functions = plan.functions.iter().map(|p| (p.declaration, p)).collect();
    let mut done = BTreeSet::new();
    for id in roots {
        visit(*id, &functions, &mut BTreeSet::new(), &mut done)?;
    }
    let mut readonly_inputs = BTreeMap::<_, BTreeMap<_, BTreeSet<_>>>::new();
    for witness in plan
        .functions
        .iter()
        .flat_map(|plan| plan.readonly_options.iter().map(|site| &site.witness))
    {
        readonly_inputs
            .entry(witness.callee)
            .or_default()
            .entry(witness.argument)
            .or_default()
            .extend(witness.place_mentions.iter().copied());
    }
    for function in &mut plan.functions {
        let mut witnessed = readonly_inputs
            .remove(&function.declaration)
            .unwrap_or_default();
        for (index, parameter) in function.parameters.iter().enumerate() {
            if matches!(parameter, Shape::SharedOptionalU32(_)) {
                function.readonly_option_mentions.extend(
                    witnessed
                        .remove(&index)
                        .ok_or("readonly Option requires a checked caller loan")?,
                );
            }
        }
        if !witnessed.is_empty() {
            return Err("unresolved readonly Option caller witness".into());
        }
    }
    if !readonly_inputs.is_empty() {
        return Err("unresolved readonly Option callee witness".into());
    }
    for function in plan
        .functions
        .iter_mut()
        .filter(|plan| !plan.vector_appends.is_empty())
    {
        let vectors = field_types
            .vectors
            .ok_or("projected Vec requires checked intrinsics")?;
        let declaration = declarations[&function.declaration];
        let capacity =
            projected_push::capacity::certify(source, declaration, vectors, |obligation| {
                done.contains(&obligation.callee)
                    && function
                        .capacity_call_loans
                        .get(&obligation.site.position)
                        .is_some_and(|loans| {
                            loans.contains(&CapacityCallLoan {
                                callee: obligation.callee,
                                argument: obligation.argument,
                                footprint: obligation.footprint,
                            })
                        })
            })?
            .ok_or("missing projected Vec capacity witness")?;
        for site in &mut function.vector_appends {
            let at = projected_push::Site {
                position: site.call,
                statement_id: site.call_statement_id,
            };
            site.max_len_before = Some(
                capacity
                    .max_len_before(at)
                    .filter(|length| *length < core_ir::VECTOR_APPEND_MAX_LENGTH)
                    .ok_or("projected Vec append requires a bounded incoming length")?,
            );
        }
    }
    Ok(plan)
}
fn check_region_binders(d: &l::Declaration, references: usize) -> Result<()> {
    if d.generics.len() != 6
        || ![
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|k| d.generics.get(*k).is_some_and(Vec::is_empty))
    {
        return Err("storage admission requires exact region-only binders".into());
    }
    let regions = d
        .generics
        .get("regions")
        .ok_or("storage declaration missing regions")?;
    if regions.len() != references {
        return Err("storage reference and region binder counts differ".into());
    }
    for (index, r) in regions.iter().enumerate() {
        if r != &serde_json::json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})
        {
            return Err("unsupported storage region declaration".into());
        }
    }
    let signature: l::Signature =
        serde_json::from_value(d.signature.clone()).map_err(|e| e.to_string())?;
    let mut index = 0;
    for input in signature.inputs {
        if let l::Type::Ref(region, _, _) = input.get() {
            if region != &serde_json::json!({"Var":{"Free":index}}) {
                return Err("storage signature has unknown region binder".into());
            }
            index += 1;
        }
    }
    Ok(())
}
fn check_inherent_identity(
    d: &l::Declaration,
    types: &BTreeMap<l::Id, &l::TypeDeclaration>,
) -> Result<()> {
    if d.src == "Normal" {
        if d.item_meta.name.is_empty() || d.item_meta.name.iter().any(|p| p.ident().is_none()) {
            return Err("storage normal callee must have a plain declaration path".into());
        }
        return Ok(());
    }
    let raw = d
        .src
        .pointer("/InherentImpl/self_ty")
        .ok_or("unsupported storage callee source")?;
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(raw.clone()).map_err(|_| "invalid storage Self type")?;
    let Shape::Record(id) = shape(ty.get())? else {
        return Err("storage inherent Self must be record".into());
    };
    let owner = types.get(&id).ok_or("unknown storage Self declaration")?;
    let name = &d.item_meta.name;
    let expected = serde_json::json!({"Impl":{"Ty":{"params":{"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},"skip_binder":raw,"kind":"InherentImplBlock"}}});
    if name.len() < 2
        || owner.item_meta.name.is_empty()
        || d.src != serde_json::json!({"InherentImpl":{"self_ty":raw}})
        || name.len() != owner.item_meta.name.len() + 1
        || !matches!(&name[name.len()-2],l::PathPart::Other(value) if value==&expected)
        || name.last().and_then(l::PathPart::ident).is_none()
        || !name[..name.len() - 2]
            .iter()
            .zip(&owner.item_meta.name)
            .all(|(a, b)| a.ident().is_some() && a.ident() == b.ident())
    {
        return Err("storage inherent path and Self identity mismatch".into());
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn check_optional_observer_for_test(
    source: &l::Source,
    declaration: &l::Declaration,
    records: &crate::scalar_core::RecordContext<'_>,
) -> Result<FunctionPlan> {
    let l::Body::Structured(body) =
        serde_json::from_value(declaration.body.clone()).map_err(|error| error.to_string())?
    else {
        return Err("expected structured observer".into());
    };
    crate::scalar_core::optional_records::observer::check(&body, &declaration.body, records)?
        .ok_or("expected its checked original Option observation")?;
    let fields = FieldTypes::shared(records);
    let scope = split::Scope::for_body(
        &body,
        &declaration.body,
        None,
        &BTreeSet::new(),
        fields,
        None,
        &BTreeSet::new(),
    )?;
    let (inputs, output) = signature_with(declaration, fields)?;
    let mut plan = FunctionPlan::empty(declaration.def_id, inputs, output);
    let types = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|ty| (ty.def_id, ty))
        .collect();
    let declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .map(|def| (def.def_id, def))
        .collect();
    let mut layouts = BTreeMap::new();
    for shape in scope.locals.values() {
        if let Shape::Record(id) | Shape::OptionalRecord(id) | Shape::Reference { record: id, .. } =
            shape
        {
            collect_layout(*id, &types, &mut layouts, fields)?;
        }
    }
    readonly_frame::check(
        &scope,
        &layouts,
        &declarations,
        &mut plan,
        declaration,
        &Default::default(),
        &body,
    )?;
    plan.readonly_frame = true;
    Ok(plan)
}
