//! Source-only footprint checks. Readonly Core handles may alias writable ones;
//! this policy admits a stronger closed-source premise only at checked calls.
use super::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Parameter(l::Id),
    Owned(l::Id),
}
struct Loan {
    leaf: l::Id,
    origin: Origin,
    start: usize,
    chain: BTreeSet<l::Id>,
}
fn access(ty: &Shape) -> Option<Access> {
    if let Shape::Reference { access, .. } = ty {
        Some(*access)
    } else {
        None
    }
}
pub(super) fn check_parameters(function: &FunctionPlan, hosted: bool) -> Result<()> {
    let refs: Vec<_> = function.parameters.iter().filter_map(access).collect();
    let ordered = refs.as_slice() == [Access::Writable, Access::Shared]
        || (hosted && refs.as_slice() == [Access::Shared]);
    let framed = function.readonly_frame && refs.iter().all(|access| *access == Access::Shared);
    if refs.iter().filter(|a| **a == Access::Writable).count() > 1
        || (refs.contains(&Access::Shared) && !ordered && !framed)
        || function
            .parameters
            .iter()
            .any(|s| matches!(s, Shape::Record(_)))
        || matches!(function.result, Shape::Reference { .. })
        || (matches!(function.result, Shape::Record(_))
            && function.owned_return.is_none()
            && !function.record_value_result)
    {
        return Err("storage admission requires ordered private writable/readonly references and scalar values".into());
    }
    Ok(())
}
pub(super) fn root(place: &l::Place) -> l::Id {
    match &place.kind {
        l::PlaceKind::Local(id) => *id,
        l::PlaceKind::Projection(base, _) => root(base),
        l::PlaceKind::Global(_) => usize::MAX,
    }
}
fn origin(
    place: &l::Place,
    owned: &BTreeMap<l::Id, usize>,
    references: &BTreeMap<l::Id, Origin>,
    retired: &BTreeSet<l::Id>,
) -> Result<Origin> {
    match &place.kind {
        l::PlaceKind::Local(id) if owned.contains_key(id) => Ok(Origin::Owned(*id)),
        l::PlaceKind::Projection(base, l::Projection::Field(None, _)) => {
            origin(base, owned, references, retired)
        }
        l::PlaceKind::Projection(base, l::Projection::Deref)
            if matches!(base.kind, l::PlaceKind::Local(_)) =>
        {
            let id = root(base);
            if retired.contains(&id) {
                return Err("readonly temporary used after its consuming call".into());
            }
            references
                .get(&id)
                .copied()
                .ok_or("borrow has no checked storage origin".into())
        }
        _ => Err("borrow requires a checked owned local or reference origin".into()),
    }
}
pub(super) fn read_places(value: &l::Rvalue) -> Vec<&l::Place> {
    fn operand(v: &l::Operand) -> Option<&l::Place> {
        match v {
            l::Operand::Copy(p, _) | l::Operand::Move(p) => Some(p),
            _ => None,
        }
    }
    match value {
        l::Rvalue::Use(o, _) | l::Rvalue::UnaryOp(_, o) => operand(o).into_iter().collect(),
        l::Rvalue::BinaryOp(_, a, b) => [operand(a), operand(b)].into_iter().flatten().collect(),
        l::Rvalue::Aggregate(_, values) => values.iter().filter_map(operand).collect(),
        l::Rvalue::Discriminant(p) => vec![p],
        l::Rvalue::Ref(b) => vec![&b.place],
    }
}
fn inert_local_scalar(destination: &l::Place, operand: &l::Operand) -> bool {
    matches!(destination.kind, l::PlaceKind::Local(_))
        && matches!(shape(destination.ty.get()), Ok(Shape::U32 | Shape::Bool))
        && match operand {
            l::Operand::Const(_) => true,
            l::Operand::Read(_) => false,
            l::Operand::Move(source) | l::Operand::Copy(source, _) => {
                matches!(source.kind, l::PlaceKind::Local(_))
                    && matches!(shape(source.ty.get()), Ok(Shape::U32 | Shape::Bool))
            }
        }
}

fn readonly_scalar_preparation(
    destination: &l::Place,
    value: &l::Rvalue,
    loan: &Loan,
    owners: &super::owner_liveness::OwnerLiveness,
) -> bool {
    let local_operand = |operand| inert_local_scalar(destination, operand);
    match value {
        l::Rvalue::Use(l::Operand::Copy(source, _), mode) if mode == "Yes" => {
            matches!(destination.kind, l::PlaceKind::Local(_))
                && matches!(shape(destination.ty.get()), Ok(Shape::U32 | Shape::Bool))
                && matches!(shape(source.ty.get()), Ok(Shape::U32 | Shape::Bool))
                && matches!(&source.kind,
                    l::PlaceKind::Projection(base, l::Projection::Field(None, _))
                        if matches!(base.kind, l::PlaceKind::Local(owner)
                            if Origin::Owned(owner) != loan.origin && owners.has_live_owner(owner)))
        }
        l::Rvalue::BinaryOp(
            l::BinaryOp::Eq
            | l::BinaryOp::Ne
            | l::BinaryOp::Lt
            | l::BinaryOp::Le
            | l::BinaryOp::Gt
            | l::BinaryOp::Ge,
            left,
            right,
        ) => local_operand(left) && local_operand(right),
        l::Rvalue::UnaryOp(l::UnaryOp::Not, operand) => local_operand(operand),
        _ => false,
    }
}

fn capacity_footprint(
    scope: &split::Scope<'_>,
    loan: &Loan,
    access: Access,
) -> Option<projected_push::capacity::CallFootprint> {
    use projected_push::capacity::CallFootprint;
    let Origin::Owned(owner) = loan.origin else {
        return None;
    };
    let statement = scope
        .statements
        .get(loan.start.checked_sub(scope.offset)?)?;
    let l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) = &statement.kind else {
        return None;
    };
    match &borrow.place.kind {
        l::PlaceKind::Projection(base, l::Projection::Field(None, field)) if matches!(base.kind, l::PlaceKind::Local(id) if id == owner) => {
            Some(CallFootprint::DisjointField(*field))
        }
        l::PlaceKind::Local(id) if *id == owner && access == Access::Shared => {
            Some(CallFootprint::WholeReadOnly)
        }
        _ => None,
    }
}

fn release_candidate(
    place: &l::Place,
    function: &FunctionPlan,
    owners: &super::owner_liveness::OwnerLiveness,
    scope: &split::Scope<'_>,
) -> Option<UnwindOwner> {
    let l::PlaceKind::Local(local) = place.kind else {
        return None;
    };
    let Some(Shape::Record(record)) = scope.locals.get(&local) else {
        return None;
    };
    (function.storage_locals.contains(&local) && owners.has_live_owner(local)).then_some(
        UnwindOwner {
            local,
            record: *record,
        },
    )
}

// A call failure ends its checked exclusive reservation. An unborrowed
// private owner can also be named by the original unwind inventory. Neither
// case establishes that the generated drop itself is silent.
fn exceptional_owned_origin(
    call: &l::CallStatement,
    writable: Option<&Loan>,
    readonly: Option<(&Loan, bool)>,
    scope: &split::Scope<'_>,
    function: &FunctionPlan,
    owners: &super::owner_liveness::OwnerLiveness,
    origins: &BTreeMap<l::Id, Origin>,
) -> Result<Option<UnwindOwner>> {
    if readonly.is_some() && writable.is_some() {
        return Ok(None);
    }
    let mut selected = None;
    let mut dead = BTreeSet::new();
    for statement in &call.on_unwind.statements {
        match &statement.kind {
            l::StatementKind::StorageDead(local) => {
                dead.insert(*local);
            }
            l::StatementKind::Drop { place, .. }
                if let Some(owner) = release_candidate(place, function, owners, scope) =>
            {
                let origin = Origin::Owned(owner.local);
                let exclusive = writable.is_some_and(|loan| loan.origin == origin);
                let unborrowed =
                    writable.is_none() && !origins.values().any(|value| *value == origin);
                let ending_readonly = readonly.is_some_and(|(loan, consumed)| {
                    consumed
                        && loan.origin == origin
                        && origins
                            .iter()
                            .all(|(id, found)| *found != origin || loan.chain.contains(id))
                });
                if !(exclusive || unborrowed || ending_readonly)
                    || selected.is_some()
                    || dead.contains(&owner.local)
                {
                    return Err(
                        "storage unwind requires one live exclusive or unborrowed owner".into(),
                    );
                }
                selected = Some(owner);
            }
            _ => {}
        }
    }
    Ok(selected)
}

fn immediately_consumed_by_getter(scope: &split::Scope<'_>, position: usize, id: l::Id) -> bool {
    let Some(l::Statement {
        kind: l::StatementKind::Call(call),
    }) = scope.statements.get(position - scope.offset + 1)
    else {
        return false;
    };
    scope.field_types.direct_getter_call(call).is_some()
        && matches!(call.call.args.as_slice(), [l::Operand::Move(place)]
            if matches!(place.kind, l::PlaceKind::Local(loan) if loan == id))
}

pub(super) fn check(
    function: &mut FunctionPlan,
    scope: &split::Scope<'_>,
    count: u64,
    declarations: &BTreeMap<l::Id, &l::Declaration>,
) -> Result<()> {
    let locals = &scope.locals;
    let mut owners = super::owner_liveness::OwnerLiveness::new(locals);
    let mut origins: BTreeMap<_, _> = function
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(i, p)| access(p).map(|_| (i + 1, Origin::Parameter(i + 1))))
        .collect();
    let mut live: BTreeSet<_> = origins.keys().copied().collect();
    let mut retired = BTreeSet::new();
    let mut owned = BTreeMap::new();
    let mut reconstructed = BTreeSet::new();
    let mut writable: Option<Loan> = None;
    let mut readonly: Option<Loan> = None;
    let mut next_append = function.vector_appends.iter().copied().peekable();
    let mut active_append: Option<VectorAppendSite> = None;
    for (position, statement) in (scope.offset..).zip(scope.statements) {
        let text_suffix = function.hosted_text_suffix.as_ref();
        if text_suffix.is_some_and(|proof| proof.ignored.contains(&position)) {
            continue;
        }
        if scope.fallthrough
            && matches!(&statement.kind, l::StatementKind::Assign(dest, l::Rvalue::Ref(_))
                if fresh_arm::is_loan(function, dest))
        {
            if writable.is_some() || readonly.is_some() || active_append.is_some() {
                return Err("fresh host record loan overlaps another storage loan".into());
            }
            continue;
        }
        if function.panic_site(&statement.kind) {
            if writable.is_some() || readonly.is_some() || active_append.is_some() {
                return Err("literal panic interrupts a temporary loan".into());
            }
            continue;
        }
        if let l::StatementKind::Switch(switch) = &statement.kind
            && scope.field_types.plain.is_some()
        {
            if writable.is_some()
                || readonly.is_some()
                || active_append.is_some()
                || live
                    .iter()
                    .any(|local| origins.get(local) != Some(&Origin::Parameter(*local)))
            {
                return Err("private scalar switch crosses a temporary loan".into());
            }
            // inspect has checked every arm. Only an original live formal
            // may provide an address here, never a consumed/released loan.
            for s in switch.branches.iter().flat_map(|arm| &arm.statements) {
                if let l::StatementKind::Assign(dst, value) = &s.kind
                    && !function.panic_site(&s.kind)
                {
                    owners.check(s)?;
                    for p in std::iter::once(dst).chain(read_places(value)) {
                        let local = root(p);
                        if retired.contains(&local)
                            || matches!(locals.get(&local), Some(Shape::Reference { .. }))
                                && !live.contains(&local)
                        {
                            return Err("private scalar branch uses a retired loan".into());
                        }
                    }
                }
            }
        }
        owners.check(statement)?;
        if let Some(exit) = function.owned_return
            && exit.statement == position
        {
            if writable.is_some()
                || readonly.is_some()
                || active_append.is_some()
                || !live.is_empty()
            {
                return Err("owned storage return requires all loans to have ended".into());
            }
            owners.finish_owned_return(exit.owner)?;
        }
        let used: Vec<_> = match &statement.kind {
            l::StatementKind::Assign(p, r) => std::iter::once(p).chain(read_places(r)).collect(),
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) => vec![p],
            l::StatementKind::Call(call) => std::iter::once(&call.dest)
                .chain(call.call.args.iter().filter_map(|o| match o {
                    l::Operand::Move(p) | l::Operand::Copy(p, _) => Some(p),
                    _ => None,
                }))
                .collect(),
            _ => vec![],
        };
        if used.iter().any(|p| retired.contains(&root(p))) {
            return Err("readonly temporary used after its consuming call".into());
        }
        if writable.is_none()
            && let Some(loan) = &readonly
        {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if Origin::Owned(*id) != loan.origin && !loan.chain.contains(id) => {}
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                    if matches!(borrow.kind, l::BorrowKind::Shared) => {}
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) if matches!(place.kind, l::PlaceKind::Local(id) if id == loan.leaf) =>
                    {}
                l::StatementKind::Assign(destination, l::Rvalue::Use(operand, _))
                    if inert_local_scalar(destination, operand) => {}
                l::StatementKind::Assign(destination, value)
                    if scope.field_types.hosted
                        && readonly_scalar_preparation(destination, value, loan, &owners) => {}
                l::StatementKind::Assign(destination, l::Rvalue::Aggregate(_, operands))
                    if operands.is_empty()
                        && matches!(destination.kind, l::PlaceKind::Local(_))
                        && matches!(scope.shape(destination.ty.get()), Ok(Shape::Enum(_))) => {}
                l::StatementKind::Call(_) => {}
                l::StatementKind::Switch(switch) if conditional::value_only(scope, switch) => {}
                _ => return Err("standalone readonly loan must end at its checked call".into()),
            }
        }
        if let Some(site) = function.readonly_options.iter().find(|site| {
            site.reservation == position || site.reborrow == position || site.call == position
        }) {
            let owner = site.witness.owner;
            if writable.is_some()
                || origins.get(&owner) != Some(&Origin::Parameter(owner))
                || access(locals.get(&owner).ok_or("unknown readonly Option owner")?)
                    != Some(Access::Shared)
            {
                return Err("readonly Option requires the original private readonly owner".into());
            }
            if site.call != position {
                continue;
            }
        }
        if let Some(site) = next_append.next_if(|site| site.reservation == position) {
            if active_append.is_some()
                || writable.is_some()
                || readonly.is_some()
                || !owners.has_live_owner(site.owner)
                || origins
                    .values()
                    .any(|origin| *origin == Origin::Owned(site.owner))
            {
                return Err(
                    "projected Vec reservation requires an unaliased live private owner".into(),
                );
            }
            active_append = Some(site);
            owners.observe(position, statement)?;
            continue;
        }
        if let Some(site) = active_append {
            if !owners.has_live_owner(site.owner)
                || used.iter().any(|place| {
                    let local = root(place);
                    local == site.owner || origins.get(&local) == Some(&Origin::Owned(site.owner))
                })
            {
                return Err("projected Vec reservation overlaps private owner access".into());
            }
            if position == site.call {
                let l::StatementKind::Call(call) = &statement.kind else {
                    return Err("projected Vec reservation has no activation call".into());
                };
                if writable.is_some() || readonly.is_some() {
                    return Err("projected Vec activation overlaps another storage loan".into());
                }
                if let Some(owner) =
                    exceptional_owned_origin(call, None, None, scope, function, &owners, &origins)?
                {
                    function.unwind_owners.insert(position, owner);
                }
                active_append = None;
                owners.observe(position, statement)?;
                continue;
            }
        }
        match &statement.kind {
            l::StatementKind::Loop(_)
                if !scope.fallthrough
                    && writable.is_none()
                    && readonly.is_none()
                    && active_append.is_none()
                    && function.readonly_loops.contains(&position) => {}
            l::StatementKind::Switch(_) if scope.field_types.plain.is_some() => {}
            l::StatementKind::Switch(switch)
                if writable.is_none()
                    && active_append.is_none()
                    && conditional::value_only(scope, switch) => {}
            l::StatementKind::Switch(switch)
                if conditional::candidate(scope, function)
                    && writable.is_none()
                    && readonly.is_none()
                    && active_append.is_none() =>
            {
                let inherited = origins
                    .iter()
                    .filter_map(|(local, origin)| {
                        (*origin == Origin::Parameter(*local) && live.contains(local))
                            .then_some(*local)
                    })
                    .collect::<BTreeSet<_>>();
                if function
                    .parameters
                    .iter()
                    .enumerate()
                    .any(|(index, shape)| {
                        access(shape) == Some(Access::Shared) && !inherited.contains(&(index + 1))
                    })
                {
                    return Err("readonly conditional requires its original live formal".into());
                }
                for arm in conditional::arms(scope, function, switch, &scope.inputs)? {
                    let mut branch = FunctionPlan::empty(
                        function.declaration,
                        function.parameters.clone(),
                        function.result.clone(),
                    );
                    branch.value_calls.clone_from(&function.value_calls);
                    branch
                        .fresh_host_records
                        .clone_from(&function.fresh_host_records);
                    check(&mut branch, &arm, count, declarations)?;
                }
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                if scope.field_types.hosted
                    && crate::scalar_core::promoted_str::is_str(borrow.place.ty.get()) =>
            {
                if writable.is_some() {
                    return Err("a string view cannot intervene in a storage reservation".into());
                }
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) => {
                let l::PlaceKind::Local(id) = dest.kind else {
                    return Err("storage loan requires a local destination".into());
                };
                if id <= function.parameters.len() || live.contains(&id) {
                    return Err("storage loan requires a fresh temporary capability".into());
                }
                let source = origin(&borrow.place, &owned, &origins, &retired)?;
                match borrow.kind {
                    l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut => {
                        if readonly.is_some() {
                            return Err(
                                "writable reservation cannot change during readonly preparation"
                                    .into(),
                            );
                        }
                        if let Some(parent) = &mut writable {
                            if !matches!(&borrow.place.kind,l::PlaceKind::Projection(base,l::Projection::Deref) if root(base)==parent.leaf)
                                || source != parent.origin
                                || !parent.chain.insert(id)
                            {
                                return Err("storage admission refuses competing loans".into());
                            }
                            parent.leaf = id;
                        } else {
                            writable = Some(Loan {
                                leaf: id,
                                origin: source,
                                start: position,
                                chain: BTreeSet::from([id]),
                            });
                        }
                    }
                    l::BorrowKind::Shared => {
                        let parent = writable.as_ref();
                        if parent.is_none()
                            && !scope.field_types.hosted
                            && !(matches!(borrow.place.kind, l::PlaceKind::Local(_))
                                && immediately_consumed_by_getter(scope, position, id))
                        {
                            return Err(
                                "readonly argument requires an active writable reservation".into(),
                            );
                        }
                        if parent.is_some_and(|loan| source == loan.origin) {
                            return Err(
                                "readonly argument aliases the reserved writable origin".into()
                            );
                        }
                        if let Some(shared) = &mut readonly {
                            if !matches!(&borrow.place.kind,l::PlaceKind::Projection(base,l::Projection::Deref) if root(base)==shared.leaf)
                                || source != shared.origin
                                || !shared.chain.insert(id)
                            {
                                return Err(
                                    "readonly argument must reborrow its checked leaf".into()
                                );
                            }
                            shared.leaf = id;
                        } else {
                            match source {
                                Origin::Owned(local) => {
                                    if reconstructed.contains(&local) {
                                        return Err("disjoint owned record must have one fresh construction".into());
                                    }
                                    if local <= function.parameters.len()
                                        || owned.get(&local).is_none_or(|created| {
                                            *created >= parent.map_or(position, |loan| loan.start)
                                        })
                                    {
                                        return Err("readonly local must be constructed before writable reservation".into());
                                    }
                                }
                                Origin::Parameter(local)
                                    if scope.field_types.hosted
                                        && parent.is_none()
                                        && locals.get(&local).and_then(access)
                                            == Some(Access::Shared) => {}
                                _ => {
                                    return Err(
                                        "readonly argument requires a fresh disjoint owned local"
                                            .into(),
                                    );
                                }
                            }

                            readonly = Some(Loan {
                                leaf: id,
                                origin: source,
                                start: position,
                                chain: BTreeSet::from([id]),
                            });
                        }
                    }
                    _ => return Err("unsupported storage loan kind".into()),
                }
                origins.insert(id, source);
                live.insert(id);
            }
            l::StatementKind::Call(call) => {
                if scope.fallthrough
                    && let Some(witness) = fresh_arm::consumer(function, call)
                {
                    if writable.is_some()
                        || readonly.is_some()
                        || active_append.is_some()
                        || !owners.has_live_owner(witness.owner)
                    {
                        return Err(
                            "fresh host record consumer requires its own active record".into()
                        );
                    }
                    owners.observe(position, statement)?;
                    continue;
                }
                if let Some(vectors) = scope.field_types.vectors
                    && vectors.matches_new_call(call)?
                {
                    if writable.is_some() || readonly.is_some() {
                        return Err("Vec::new cannot intervene in a storage reservation".into());
                    }
                    owners.observe(position, statement)?;
                    continue;
                }
                let l::Function::Regular(reference) = &call.call.func;
                let l::FunctionKind::Fun(id) = reference.kind;
                let callee = declarations.get(&id).ok_or("unknown storage callee")?;
                let regions = reference
                    .generics
                    .get("regions")
                    .ok_or("storage call missing regions")?;
                if reference.generics.len() != 4
                    || !["types", "const_generics", "trait_refs"]
                        .iter()
                        .all(|k| reference.generics.get(*k).is_some_and(Vec::is_empty))
                    || regions.len() != callee.generics.get("regions").map_or(0, Vec::len)
                    || regions.iter().any(|r| {
                        r.as_object().is_none_or(|o| o.len() != 1)
                            || r["Body"].as_u64().is_none_or(|n| n >= count)
                    })
                {
                    return Err("storage call region instantiation mismatch".into());
                }
                let mut consumed = vec![];
                for argument in &call.call.args {
                    if let l::Operand::Move(p) | l::Operand::Copy(p, _) = argument
                        && let Some(kind) = access(&scope.shape(p.ty.get())?)
                    {
                        let l::Operand::Move(l::Place {
                            kind: l::PlaceKind::Local(local),
                            ..
                        }) = argument
                        else {
                            return Err("storage call requires one explicit loan move".into());
                        };
                        if retired.contains(local) {
                            return Err("readonly temporary used after its consuming call".into());
                        }
                        consumed.push((kind, *local));
                    }
                }
                let expected: Vec<_> = writable
                    .as_ref()
                    .map(|l| (Access::Writable, l.leaf))
                    .into_iter()
                    .chain(readonly.as_ref().map(|l| (Access::Shared, l.leaf)))
                    .collect();
                let prepares_value = scope.field_types.hosted
                    && writable.is_none()
                    && readonly.is_some()
                    && consumed.is_empty()
                    && function.value_calls.contains(&id);
                if consumed != expected && !prepares_value {
                    return Err("storage call must consume exactly its reserved loan".into());
                }
                if scope.field_types.hosted
                    && !text_suffix.is_some_and(|proof| proof.call == position)
                    && let Some(owner) = exceptional_owned_origin(
                        call,
                        writable.as_ref(),
                        readonly.as_ref().map(|loan| (loan, !prepares_value)),
                        scope,
                        function,
                        &owners,
                        &origins,
                    )?
                {
                    function.unwind_owners.insert(position, owner);
                }
                if !function.vector_appends.is_empty() && function.callees.contains(&id) {
                    let grants = [
                        writable.as_ref().map(|loan| (loan, Access::Writable)),
                        readonly.as_ref().map(|loan| (loan, Access::Shared)),
                    ];
                    for (argument, operand) in call.call.args.iter().enumerate() {
                        if let l::Operand::Move(place) = operand
                            && let l::PlaceKind::Local(local) = place.kind
                            && let Some((loan, access)) =
                                grants.iter().flatten().find(|(loan, _)| loan.leaf == local)
                            && let Some(footprint) = capacity_footprint(scope, loan, *access)
                        {
                            function
                                .capacity_call_loans
                                .entry(position)
                                .or_default()
                                .push(CapacityCallLoan {
                                    callee: id,
                                    argument,
                                    footprint,
                                });
                        }
                    }
                }
                if !prepares_value && let Some(shared) = readonly.take() {
                    retired.extend(shared.chain.iter().copied());
                }
                for (_, id) in consumed {
                    live.remove(&id);
                    origins.remove(&id);
                    retired.remove(&id);
                }
                writable = None;
                if scope.field_types.hosted
                    && let l::PlaceKind::Local(local) = call.dest.kind
                    && matches!(locals.get(&local), Some(Shape::Record(_)))
                    && local != 0
                    && local > function.parameters.len()
                    && owned.insert(local, position).is_some()
                {
                    reconstructed.insert(local);
                }
            }
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                if writable.is_some() {
                    let scalar = matches!(locals.get(id), Some(Shape::U32 | Shape::Bool))
                        || text_suffix.is_some_and(|proof| proof.enum_live == position);
                    let new_readonly = matches!(statement.kind, l::StatementKind::StorageLive(_))
                        && matches!(
                            locals.get(id),
                            Some(Shape::Reference {
                                access: Access::Shared,
                                ..
                            })
                        )
                        && *id > function.parameters.len()
                        && !live.contains(id)
                        && !retired.contains(id);
                    if !scalar && !new_readonly {
                        return Err("storage reservation permits only scalar or fresh readonly lifetime markers".into());
                    }
                }
                if matches!(statement.kind, l::StatementKind::StorageLive(_))
                    && retired.contains(id)
                {
                    return Err("readonly temporary must end before reuse".into());
                }
                live.remove(id);
                origins.remove(id);
                retired.remove(id);
            }
            l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Copy(..), _))
                if writable.is_some()
                    && text_suffix.is_some_and(|proof| proof.enum_copy == position) => {}
            l::StatementKind::Assign(dest, l::Rvalue::Use(operand, _)) if writable.is_some() => {
                if !matches!(dest.kind, l::PlaceKind::Local(_))
                    || !matches!(shape(dest.ty.get())?, Shape::U32 | Shape::Bool)
                    || !matches!(
                        operand,
                        l::Operand::Const(_)
                            | l::Operand::Move(l::Place {
                                kind: l::PlaceKind::Local(_),
                                ..
                            })
                            | l::Operand::Copy(
                                l::Place {
                                    kind: l::PlaceKind::Local(_),
                                    ..
                                },
                                _
                            )
                    )
                {
                    return Err(
                        "storage reservation permits only inert local scalar preparation".into(),
                    );
                }
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) if writable.is_some() => {
                if !matches!(p.kind, l::PlaceKind::Local(_))
                    || !matches!(shape(p.ty.get())?, Shape::U32 | Shape::Bool)
                {
                    return Err("storage reservation forbids reading a borrowed base".into());
                }
            }
            l::StatementKind::Drop { place, .. }
                if scope.field_types.hosted
                    && let Some(owner) = release_candidate(place, function, &owners, scope) =>
            {
                if writable.is_some()
                    || readonly.is_some()
                    || origins
                        .values()
                        .any(|origin| *origin == Origin::Owned(owner.local))
                {
                    return Err("storage owner release requires all loans to have ended".into());
                }
                function.drop_owners.insert(position, owner);
            }
            _ if writable.is_some() => {
                return Err("storage reservation must end at its next typed call".into());
            }
            l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Adt(_, None, None), _),
            ) if matches!(shape(dest.ty.get())?, Shape::Record(_)) => {
                let l::PlaceKind::Local(id) = dest.kind else {
                    return Err("fresh disjoint record requires a local constructor".into());
                };
                if id == 0 && function.record_value_result {
                    // The exact producer constructs its ordinary by-value
                    // return; it never introduces a private storage loan here.
                    owners.observe(position, statement)?;
                    continue;
                }
                if id == 0 || id <= function.parameters.len() {
                    return Err("fresh disjoint record requires an owned local".into());
                }
                // Preserve the old mutable-only policy for pre-borrow replacements;
                // only a proposed disjoint readonly origin needs one constructor.
                if owned.insert(id, position).is_some() {
                    reconstructed.insert(id);
                }
            }
            _ => {}
        }
        owners.observe(position, statement)?;
    }
    if writable.is_some()
        || readonly.is_some()
        || active_append.is_some()
        || next_append.next().is_some()
    {
        return Err("storage loan is not consumed".into());
    }
    // Source metadata is read only. The implementation never turns region IDs
    // or readonly access into a claim of global no-alias for Core references.
    Ok(())
}
