//! Bound the length of one freshly constructed projected Vec on normal edges.
//! The future caller must still validate ownership, ordinary call effects and
//! unwinding with the storage planner.
use super::*;

const MAX_PUSHES: u32 = 256;
const INCOMPLETE_ORIGIN: &str = "projected Vec capacity requires one fresh Vec::new field move";
const OWNER_ESCAPE: &str = "projected Vec capacity cannot track this access to its owner or loan";
const CALL_ESCAPE: &str = "projected Vec capacity requires a checked nonescaping storage call";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallFootprint {
    DisjointField(usize),
    WholeReadOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CallObligation {
    pub(crate) site: Site,
    pub(crate) callee: l::Id,
    pub(crate) argument: usize,
    pub(crate) footprint: CallFootprint,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) initializer: Site,
    pub(crate) constructor: Site,
    pub(crate) owner: l::Id,
    pub(crate) field: usize,
    pub(crate) activations: Vec<Site>,
}

impl Bound {
    /// Normal execution starts at length zero. Each preceding activation can
    /// finish at most once on a path reaching this particular call.
    pub(crate) fn max_len_before(&self, call: Site) -> Option<u32> {
        self.activations
            .iter()
            .position(|site| *site == call)
            .map(|position| position as u32)
    }
}

/// The callback must consume an effect witness for this exact closed ordinary
/// storage call and argument. It must rule out escaping the input, and for
/// WholeReadOnly it must also rule out all writes through the input. A mere
/// Rust signature, or an opaque host call, is insufficient to issue the bound.
pub(crate) fn certify(
    source: &l::Source,
    declaration: &l::Declaration,
    vectors: &Intrinsics,
    mut checked_storage_call: impl FnMut(CallObligation) -> bool,
) -> Result<Option<Bound>> {
    let catalog = Catalog::build(source, declaration, vectors)?;
    let Some(target) = catalog.sites().next() else {
        return Ok(None);
    };
    let activations: Vec<_> = catalog.sites().map(|candidate| candidate.call).collect();
    if activations.len() > MAX_PUSHES as usize
        || catalog.sites().any(|site| {
            (site.owner, site.owner_type, site.field)
                != (target.owner, target.owner_type, target.field)
        })
    {
        return Err("projected Vec capacity requires one field and at most 256 activations".into());
    }
    let raw = &declaration.body["Structured"];
    let body: l::StructuredBody = serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
    let raw = raw["body"]["statements"]
        .as_array()
        .ok_or(INCOMPLETE_ORIGIN)?;
    let sequence = &body.body.statements;
    let origin = fresh_origin(sequence, raw, &body, vectors, target)?;
    let mut covered_through = origin.constructor;
    let mut retired = false;
    let mut returned = false;
    let last = activations.last().expect("catalog is nonempty").position;
    for (position, statement) in sequence.iter().enumerate().skip(origin.constructor + 1) {
        let kind = &raw[position]["kind"];
        let moved_initializer_drop = matches!(&statement.kind,
            l::StatementKind::Drop { place, kind, .. }
                if local(place) == Some(origin.vector) && kind == "Conditional");
        if (occurrences(kind, origin.vector) != 0 && !moved_initializer_drop)
            || (returned && occurrences(kind, 0) != 0)
        {
            return Err(OWNER_ESCAPE.into());
        }
        if position <= covered_through || catalog.at_call(position).is_some() {
            continue;
        }
        if catalog.at_reservation(position).is_some() && !retired {
            continue;
        }
        let owner_uses = occurrences(kind, target.owner);
        match &statement.kind {
            l::StatementKind::Switch(_)
            | l::StatementKind::Loop(_)
            | l::StatementKind::Break(_)
            | l::StatementKind::Continue(_)
            | l::StatementKind::Panic(_)
            | l::StatementKind::UnwindResume
            | l::StatementKind::UnwindTerminate(_)
            | l::StatementKind::UndefinedBehavior => {
                return Err("projected Vec capacity requires a straight-line owner scope".into());
            }
            l::StatementKind::Return if position != sequence.len() - 1 || position <= last => {
                return Err(OWNER_ESCAPE.into());
            }
            l::StatementKind::StorageLive(id) if [target.owner, origin.vector].contains(id) => {
                return Err(OWNER_ESCAPE.into());
            }
            l::StatementKind::StorageDead(id) if *id == target.owner => {
                if position <= last {
                    return Err(OWNER_ESCAPE.into());
                }
                retired = true;
            }
            l::StatementKind::Drop { place, kind, .. } if local(place) == Some(target.owner) => {
                if position <= last || (retired && kind != "Conditional") {
                    return Err(OWNER_ESCAPE.into());
                }
                retired = true;
            }
            l::StatementKind::Assign(destination, l::Rvalue::Use(l::Operand::Move(place), _))
                if local(destination) == Some(0) && local(place) == Some(target.owner) =>
            {
                if position <= last || retired || !same_type(destination.ty.get(), place.ty.get()) {
                    return Err(OWNER_ESCAPE.into());
                }
                retired = true;
                returned = true;
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place))
                if !retired && local(place) == Some(target.owner) =>
            {
                // Charon retains a borrow-checker marker after the aggregate.
            }
            l::StatementKind::Assign(destination, l::Rvalue::Use(operand, _))
                if !retired
                    && local(destination).is_some()
                    && owner_uses == 1
                    && matches!(operand, l::Operand::Copy(place, _) | l::Operand::Move(place)
                        if matches!(place.ty.get(), l::Type::Scalar(_))
                            && first_owner_field(source, &body, place)
                                .is_some_and(|(owner, field)| owner == target.owner && field != target.field)) =>
            {
                // A by-value scalar read of a separately declared field has no alias.
            }
            l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))
                if !retired && owner_uses == 1 =>
            {
                let footprint = if local(&borrow.place) == Some(target.owner)
                    && matches!(borrow.kind, l::BorrowKind::Shared)
                {
                    CallFootprint::WholeReadOnly
                } else if let Ok((owner, _, field)) = field_origin(source, &body, &borrow.place)
                    && owner == target.owner
                    && field != target.field
                {
                    CallFootprint::DisjointField(field)
                } else {
                    return Err(OWNER_ESCAPE.into());
                };
                let loan = loan_slot(&body, raw, destination, borrow)?;
                let effect = consuming_call(source, &body, raw, position + 1, loan, footprint)?;
                if raw[position + 1..=effect.site.position]
                    .iter()
                    .any(|statement| occurrences(&statement["kind"], target.owner) != 0)
                {
                    return Err(OWNER_ESCAPE.into());
                }
                if !checked_storage_call(effect) {
                    return Err(CALL_ESCAPE.into());
                }
                covered_through = effect.site.position;
            }
            _ if owner_uses != 0 => return Err(OWNER_ESCAPE.into()),
            _ => {}
        }
    }
    if !matches!(
        sequence.last().map(|statement| &statement.kind),
        Some(l::StatementKind::Return)
    ) {
        return Err(OWNER_ESCAPE.into());
    }
    Ok(Some(Bound {
        initializer: site(raw, origin.initializer)?,
        constructor: site(raw, origin.constructor)?,
        owner: target.owner,
        field: target.field,
        activations,
    }))
}

struct Origin {
    constructor: usize,
    initializer: usize,
    vector: l::Id,
}

fn fresh_origin(
    sequence: &[l::Statement],
    raw: &[Value],
    body: &l::StructuredBody,
    vectors: &Intrinsics,
    target: &Candidate,
) -> Result<Origin> {
    let (constructor, vector_place) = sequence[..target.reservation.position]
        .iter()
        .enumerate()
        .find_map(|(i, statement)| match &statement.kind {
            l::StatementKind::Assign(
                destination,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), operands),
            ) if local(destination) == Some(target.owner)
                && adt.id == target.owner_type
                && matches!(destination.ty.get(), l::Type::Adt(expected) if expected == adt) =>
            {
                match operands.get(target.field)? {
                    l::Operand::Move(place) => Some((i, place)),
                    _ => None,
                }
            }
            _ => None,
        })
        .ok_or(INCOMPLETE_ORIGIN)?;
    let vector = local(vector_place)
        .filter(|id| *id > body.locals.arg_count && *id != target.owner)
        .ok_or(INCOMPLETE_ORIGIN)?;
    let l::StatementKind::Assign(_, l::Rvalue::Ref(reservation)) =
        &sequence[target.reservation.position].kind
    else {
        return Err(INCOMPLETE_ORIGIN.into());
    };
    if !same_type(vector_place.ty.get(), reservation.place.ty.get())
        || !typed_local(body, vector).is_some_and(|ty| same_type(ty, vector_place.ty.get()))
        || occurrences(&raw[constructor]["kind"], vector) != 1
        || occurrences(&raw[constructor]["kind"], target.owner) != 1
    {
        return Err(INCOMPLETE_ORIGIN.into());
    }
    let mut initializer = None;
    for (position, statement) in sequence[..constructor].iter().enumerate() {
        let kind = &raw[position]["kind"];
        if occurrences(kind, target.owner) != 0 {
            return Err(INCOMPLETE_ORIGIN.into());
        }
        if occurrences(kind, vector) == 0 {
            continue;
        }
        let l::StatementKind::Call(call) = &statement.kind else {
            return Err(INCOMPLETE_ORIGIN.into());
        };
        if local(&call.dest) != Some(vector)
            || !same_type(call.dest.ty.get(), vector_place.ty.get())
            || occurrences(kind, vector) != 1
            || !vectors.matches_new_call(call)?
            || initializer.replace(position).is_some()
        {
            return Err(INCOMPLETE_ORIGIN.into());
        }
    }
    let initializer = initializer.ok_or(INCOMPLETE_ORIGIN)?;
    for (local, begin) in [(target.owner, constructor), (vector, initializer)] {
        if sequence[..begin]
            .iter()
            .filter(|s| matches!(s.kind, l::StatementKind::StorageLive(id) if id == local))
            .count()
            != 1
            || sequence[..constructor]
                .iter()
                .any(|s| matches!(s.kind, l::StatementKind::StorageDead(id) if id == local))
        {
            return Err(INCOMPLETE_ORIGIN.into());
        }
    }
    Ok(Origin {
        constructor,
        initializer,
        vector,
    })
}

fn first_owner_field(
    source: &l::Source,
    body: &l::StructuredBody,
    mut place: &l::Place,
) -> Option<(l::Id, usize)> {
    while let l::PlaceKind::Projection(base, l::Projection::Field(None, _)) = &place.kind {
        if let Ok((owner, _, field)) = field_origin(source, body, place) {
            return Some((owner, field));
        }
        place = base;
    }
    None
}

fn scalar_preparation(statement: &l::Statement, body: &l::StructuredBody) -> bool {
    let scalar = |ty: &l::Type| {
        matches!(
            super::super::super::ty(ty),
            Ok(core_ir::Type::Bool | core_ir::Type::UInt(core_ir::UInt::U32))
        )
    };
    match &statement.kind {
        l::StatementKind::StorageLive(id) => typed_local(body, *id).is_some_and(scalar),
        l::StatementKind::Assign(destination, l::Rvalue::Use(operand, _))
            if local(destination).is_some_and(|id| typed_local(body, id).is_some_and(scalar))
                && scalar(destination.ty.get()) =>
        {
            match operand {
                l::Operand::Const(value) => scalar(value.get().ty.get()),
                l::Operand::Read(_) => false,
                l::Operand::Copy(place, _) | l::Operand::Move(place) => {
                    local(place).is_some_and(|id| typed_local(body, id).is_some_and(scalar))
                        && scalar(place.ty.get())
                }
            }
        }
        _ => false,
    }
}

fn loan_slot(
    body: &l::StructuredBody,
    raw: &[Value],
    destination: &l::Place,
    borrow: &l::Borrow,
) -> Result<l::Id> {
    let id = local(destination)
        .filter(|id| *id > body.locals.arg_count)
        .ok_or(OWNER_ESCAPE)?;
    let l::Type::Ref(region, referent, access) = destination.ty.get() else {
        return Err(OWNER_ESCAPE.into());
    };
    if !same_type(referent.get(), borrow.place.ty.get())
        || !matches!(
            (&borrow.kind, access),
            (l::BorrowKind::Shared, l::Mutability::Shared)
                | (
                    l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut,
                    l::Mutability::Mut
                )
        )
        || !matches!(typed_local(body, id), Some(l::Type::Ref(r, t, a))
            if r == region && a == access && same_type(t.get(), referent.get()))
        || raw
            .iter()
            .map(|statement| occurrences(&statement["kind"], id))
            .sum::<usize>()
            != 2
    {
        return Err(OWNER_ESCAPE.into());
    }
    Ok(id)
}

// An ordinary loan has only its definition and one consumption on the normal
// path. One adjacent exact dereference reborrow is enough for this source lane.
fn consuming_call(
    source: &l::Source,
    body: &l::StructuredBody,
    raw: &[Value],
    mut position: usize,
    mut loan: l::Id,
    footprint: CallFootprint,
) -> Result<CallObligation> {
    let sequence = &body.body.statements;
    if let Some(l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))) =
        sequence.get(position).map(|statement| &statement.kind)
        && let l::PlaceKind::Projection(parent, l::Projection::Deref) = &borrow.place.kind
        && local(parent) == Some(loan)
    {
        if !matches!(parent.ty.get(), l::Type::Ref(_, referent, access)
            if same_type(referent.get(), borrow.place.ty.get())
                && (*access == l::Mutability::Mut || matches!(borrow.kind, l::BorrowKind::Shared)))
            || (footprint == CallFootprint::WholeReadOnly
                && !matches!(borrow.kind, l::BorrowKind::Shared))
        {
            return Err(OWNER_ESCAPE.into());
        }
        loan = loan_slot(body, raw, destination, borrow)?;
        position += 1;
    }
    while sequence
        .get(position)
        .is_some_and(|s| scalar_preparation(s, body))
    {
        position += 1;
    }
    let Some(l::StatementKind::Call(call)) = sequence.get(position).map(|s| &s.kind) else {
        return Err(CALL_ESCAPE.into());
    };
    let argument = call
        .call
        .args
        .iter()
        .position(
            |operand| matches!(operand, l::Operand::Move(place) if local(place) == Some(loan)),
        )
        .ok_or(CALL_ESCAPE)?;
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(callee) = reference.kind;
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == callee);
    let Some(declaration) = declarations.next() else {
        return Err(CALL_ESCAPE.into());
    };
    if !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declarations.next().is_some()
        || !declaration.body["Structured"].is_object()
        || declaration.signature["abi"] != "Rust"
        || declaration.signature["is_unsafe"] != false
        || call.call.safety != "Inherit"
    {
        return Err(CALL_ESCAPE.into());
    }
    Ok(CallObligation {
        site: site(raw, position)?,
        callee,
        argument,
        footprint,
    })
}

fn occurrences(kind: &Value, local: l::Id) -> usize {
    if let Some(call) = kind.get("Call") {
        return ["call", "dest"]
            .iter()
            .map(|key| local_place_occurrences(&call[*key], local))
            .sum();
    }
    if let Some(drop) = kind.get("Drop") {
        return local_place_occurrences(&drop["place"], local);
    }
    local_place_occurrences(kind, local)
}

fn site(raw: &[Value], position: usize) -> Result<Site> {
    let statement_id = raw[position]["id"]
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or("projected Vec capacity requires original statement IDs")?;
    Ok(Site {
        position,
        statement_id,
    })
}

#[cfg(test)]
mod tests;
