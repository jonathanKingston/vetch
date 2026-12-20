//! Validate the bounded readonly String view in structured source.
use super::super::host_window;
use super::{Analyzer, Result, l, method::Method, same_ref, shared_ref};
use crate::scalar_core::{local_place_occurrences, promoted_str, wire_views};
use std::collections::BTreeMap;
use std::ptr;

impl Analyzer<'_, '_> {
    pub(super) fn check_window<'window>(
        &mut self,
        statements: &'window [l::Statement],
        start: usize,
        owner: l::Id,
        receiver: l::Id,
        view: l::Id,
        place: &'window l::Place,
    ) -> Result<()> {
        let mut scope = Window {
            owner,
            owner_dead: false,
            receiver,
            receiver_dead: false,
            views: Vec::new(),
            readonly_field: self
                .plan
                .readonly_field
                .as_ref()
                .is_some_and(|sites| sites.receiver == receiver),
        };
        let mut uses = Uses::default();
        self.add_view(&mut scope, &mut uses, view, place, Origin::Owner)?;
        let transition = self.window_block(statements, start, &mut scope, &mut uses, true)?;
        if transition == Transition::Fallthrough {
            return Err("String view lacks explicit storage ends".into());
        }
        if !uses.complete() {
            return Err("String view escapes its local scope".into());
        }
        Ok(())
    }

    fn add_view<'window>(
        &self,
        scope: &mut Window<'window>,
        uses: &mut Uses,
        id: l::Id,
        place: &'window l::Place,
        origin: Origin,
    ) -> Result<()> {
        let expected = local_place_occurrences(self.raw, id);
        if scope.protects(id) || uses.locals.insert(id, (1, expected)).is_some() {
            return Err("String view storage was reused".into());
        }
        scope.views.push(View {
            id,
            place,
            origin,
            state: ViewState::Available,
        });
        Ok(())
    }

    fn window_block<'window>(
        &mut self,
        statements: &'window [l::Statement],
        start: usize,
        scope: &mut Window<'window>,
        uses: &mut Uses,
        root: bool,
    ) -> Result<Transition> {
        for (pos, statement) in statements.iter().enumerate().skip(start) {
            match &statement.kind {
                l::StatementKind::StorageLive(id) if *id == scope.owner => {
                    return Err("String view outlives its source owner".into());
                }
                l::StatementKind::StorageDead(id) if *id == scope.owner => {
                    if scope.owner_dead
                        || !scope.receiver_dead
                        || scope
                            .views
                            .iter()
                            .any(|view| view.state != ViewState::Retired)
                    {
                        return Err("String view outlives its source owner".into());
                    }
                    scope.owner_dead = true;
                }
                l::StatementKind::StorageDead(id)
                    if *id == scope.receiver && !scope.receiver_dead =>
                {
                    scope.receiver_dead = true;
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if *id == scope.receiver =>
                {
                    return Err("String receiver storage was reused".into());
                }
                l::StatementKind::StorageLive(id) => {
                    if scope.protects(*id) {
                        return Err("String view storage was reused".into());
                    }
                }
                l::StatementKind::StorageDead(id) => {
                    if let Some(view) = scope.views.iter_mut().find(|view| view.id == *id) {
                        if view.state == ViewState::Retired {
                            return Err("String view storage ended twice".into());
                        }
                        view.state = ViewState::Retired;
                    }
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place))
                    if scope.readonly_field
                        && matches!(place.kind, l::PlaceKind::Local(id) if !scope.protects(id)) => {
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                    scope.use_view(uses, place, 1)?;
                }
                l::StatementKind::Assign(dest, l::Rvalue::Ref(reborrow))
                    if scope.view_base(&reborrow.place) =>
                {
                    let base = promoted_str::reborrow(reborrow)?;
                    let origin = scope.use_view(uses, base, 2)?.origin;
                    let alias = self.fresh_ref(dest, &statements[..pos])?;
                    if !matches!((shared_ref(dest.ty.get()),shared_ref(base.ty.get())),(Some((_,a)),Some((_,b))) if a == b)
                    {
                        return Err("String view reborrow does not preserve its source".into());
                    }
                    self.add_view(scope, uses, alias, dest, origin)?;
                    if scope.readonly_field {
                        self.plan
                            .readonly_field
                            .as_mut()
                            .expect("registered field view")
                            .aliases
                            .insert(alias);
                    }
                }
                l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Copy(input, _), _))
                    if !scope.readonly_field && scope.view_base(input) =>
                {
                    let origin = scope.use_view(uses, input, 1)?.origin;
                    let alias = self.fresh_ref(dest, &statements[..pos])?;
                    if !matches!((shared_ref(dest.ty.get()),shared_ref(input.ty.get())),(Some((_,a)),Some((_,b))) if a == b)
                    {
                        return Err("String view copy does not preserve its source".into());
                    }
                    self.add_view(scope, uses, alias, dest, origin)?;
                }
                l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow))
                    if self.host_comparison(scope).is_some()
                        && matches!(borrow.place.kind, l::PlaceKind::Global(_)) =>
                {
                    promoted_str::literal(borrow, self.records)?;
                    let alias = self.fresh_ref(dest, &statements[..pos])?;
                    if !matches!(shared_ref(dest.ty.get()), Some((_, adt))
                        if matches!(borrow.place.ty.get(), l::Type::Adt(source) if adt==source))
                    {
                        return Err("host comparison literal type does not match its view".into());
                    }
                    self.add_view(scope, uses, alias, dest, Origin::Promoted)?;
                }
                l::StatementKind::Assign(dest, rvalue)
                    if self.independent_assignment(scope, dest, rvalue) => {}
                l::StatementKind::Call(call) => {
                    self.window_call(call, &statements[..pos], scope, uses)?;
                }
                l::StatementKind::Switch(choice)
                    if matches!(&choice.data.scrutinee, l::Scrutinee::Value(value)
                        if self.scalar_read(scope, value)) =>
                {
                    if scope.readonly_field {
                        crate::scalar_core::switch_plan::validate(choice, core_ir::Type::Bool)?;
                    }
                    uses.control_flow = true;
                    if !self.window_switch(choice, scope, uses)? {
                        return Ok(Transition::Terminated);
                    }
                }
                l::StatementKind::Return
                | l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                    if scope.receiver_dead =>
                {
                    if scope.readonly_field
                        && (!matches!(statement.kind, l::StatementKind::Return)
                            || scope
                                .views
                                .iter()
                                .any(|view| view.state != ViewState::Retired))
                    {
                        return Err(
                            "private String view requires all loans retired on return".into()
                        );
                    }
                    return Ok(Transition::Terminated);
                }
                _ => return Err("String view must be consumed in its local readonly scope".into()),
            }
            if root && scope.receiver_dead {
                if scope
                    .views
                    .iter()
                    .all(|view| view.state == ViewState::Retired)
                {
                    return Ok(Transition::Complete);
                }
                // Across a conditional, unused storage can remain after the
                // last Rust reference access. All raw place uses must already
                // belong to this witness before ordinary lowering takes over.
                if !scope.readonly_field && uses.control_flow && uses.complete() {
                    return Ok(Transition::Complete);
                }
            }
        }
        Ok(Transition::Fallthrough)
    }

    fn window_switch<'window>(
        &mut self,
        choice: &'window l::Switch,
        scope: &mut Window<'window>,
        uses: &mut Uses,
    ) -> Result<bool> {
        let inherited = scope.views.len();
        let mut joined: Option<Window<'window>> = None;
        for branch in &choice.branches {
            let mut state = scope.clone();
            if self.window_block(&branch.statements, 0, &mut state, uses, false)?
                == Transition::Terminated
            {
                continue;
            }
            if state.views[inherited..]
                .iter()
                .any(|view| view.state != ViewState::Retired)
            {
                return Err("String view escapes a conditional arm".into());
            }
            state.views.truncate(inherited);
            if let Some(first) = &joined
                && (state.owner_dead != first.owner_dead
                    || state.receiver_dead != first.receiver_dead
                    || !state
                        .views
                        .iter()
                        .map(|view| view.state)
                        .eq(first.views.iter().map(|view| view.state)))
            {
                return Err("String view liveness differs across conditional exits".into());
            }
            joined = Some(state);
        }
        let Some(joined) = joined else {
            return Ok(false);
        };
        *scope = joined;
        Ok(true)
    }

    fn window_call<'window>(
        &mut self,
        call: &'window l::CallStatement,
        prefix: &[l::Statement],
        scope: &mut Window<'window>,
        uses: &mut Uses,
    ) -> Result<()> {
        if scope.readonly_field {
            return self.consume_readonly_field(call, scope, uses);
        }
        if self.host_comparison(scope) == Some(host_window::target(call)) {
            return self.compare_host_text(call, scope, uses);
        }
        let text = &self.records.owned_text;
        // A closed owned reader may pass a single short-lived view to a
        // checked text callee. Its result is owned. Discovery and lowering
        // independently check the exact unwind against the drop plan.
        if self.records.owned_reader
            && crate::scalar_core::text_calls::call(call, self.records, true, Some(self.bound))?
                .is_some()
        {
            let [l::Operand::Move(input)] = call.call.args.as_slice() else {
                return Err("owned reader requires a single moved text view".into());
            };
            if !matches!(call.dest.kind,l::PlaceKind::Local(id) if !scope.protects(id))
                || matches!(call.dest.ty.get(), l::Type::Ref(..))
            {
                return Err("owned reader view escapes through the result".into());
            }
            scope.use_view(uses, input, 1)?.state = ViewState::Moved;
            return Ok(());
        }
        let from = text.validate_from_str_call(call, true)?;
        let method = text.validate_str_method(call, true)?;
        if !from && method.is_none() {
            return Err("String view must be consumed in its local readonly scope".into());
        }
        let [l::Operand::Move(input)] = call.call.args.as_slice() else {
            return Err("String view requires one consuming String::from".into());
        };
        let l::Function::Regular(target) = &call.call.func;
        let output =
            local_base(&call.dest).filter(|_| matches!(call.dest.kind, l::PlaceKind::Local(_)));
        if output.is_none_or(|id| scope.protects(id))
            || !wire_views::body_region(&target.generics["regions"][0], self.bound)
        {
            return Err(if from {
                "String view consumer cannot replace its owner or escape".into()
            } else {
                "str method destination or region escapes its readonly scope".into()
            });
        }
        if from {
            if !text.is_string(call.dest.ty.get()) {
                return Err("String view consumer cannot replace its owner or escape".into());
            }
            if scope.view_base(input) {
                scope.use_view(uses, input, 1)?.state = ViewState::Moved;
            } else if local_base(input).is_none_or(|id| scope.protects(id)) || !uses.control_flow {
                return Err("String view use requires its matching live local".into());
            }
            return Ok(());
        }
        let argument = scope.use_view(uses, input, 1)?;
        argument.state = ViewState::Moved;
        let origin = argument.origin;
        let output = output.expect("checked readonly method result");
        if !self.plan.methods.insert((argument.id, output)) {
            return Err("duplicate scoped str method".into());
        }
        if method == Some(Method::Trim) {
            let alias = self.fresh_ref(&call.dest, prefix)?;
            self.add_view(scope, uses, alias, &call.dest, origin)?;
        }
        Ok(())
    }

    fn consume_readonly_field(
        &self,
        call: &l::CallStatement,
        scope: &mut Window<'_>,
        uses: &mut Uses,
    ) -> Result<()> {
        if !matches!(call.dest.kind, l::PlaceKind::Local(id) if !scope.protects(id))
            || matches!(call.dest.ty.get(), l::Type::Ref(..))
        {
            return Err(
                "private String window call can neither return a reference nor replace its owner"
                    .into(),
            );
        }
        let mut text = Vec::new();
        for (slot, argument) in call.call.args.iter().enumerate() {
            match argument {
                l::Operand::Move(place) if scope.view_base(place) => {
                    scope.use_view(uses, place, 1)?.state = ViewState::Moved;
                    text.push(slot);
                }
                l::Operand::Move(place) | l::Operand::Copy(place, _)
                    if local_base(place).is_some_and(|id| scope.protects(id)) =>
                {
                    return Err(
                        "private String window call cannot pass its owner or bypass the view"
                            .into(),
                    );
                }
                _ => {}
            }
        }
        self.readonly_field_call(call, &text)
    }

    fn host_comparison(&self, scope: &Window<'_>) -> Option<l::Id> {
        self.comparison
            .filter(|(owner, _)| *owner == scope.owner)
            .map(|(_, comparison)| comparison)
    }

    fn compare_host_text(
        &mut self,
        call: &l::CallStatement,
        scope: &mut Window<'_>,
        uses: &mut Uses,
    ) -> Result<()> {
        let [l::Operand::Move(left), l::Operand::Move(right)] = call.call.args.as_slice() else {
            return Err("host text comparison requires two moved readonly text arguments".into());
        };
        if !host_window::call_arguments(call, 2, self.bound)
            || !matches!(call.dest.kind, l::PlaceKind::Local(id) if !scope.protects(id))
            || !matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool))
        {
            return Err("host text comparison requires a scoped Boolean call".into());
        }
        for (argument, origin) in [(left, Origin::Owner), (right, Origin::Promoted)] {
            let view = scope.use_view(uses, argument, 1)?;
            if view.origin != origin {
                return Err(
                    "host text comparison requires the owned view followed by a promoted literal"
                        .into(),
                );
            }
            view.state = ViewState::Moved;
        }
        self.plan.host_comparisons.insert(ptr::from_ref(call));
        Ok(())
    }

    fn independent_assignment(
        &self,
        scope: &Window<'_>,
        dest: &l::Place,
        value: &l::Rvalue,
    ) -> bool {
        if !matches!(dest.kind, l::PlaceKind::Local(id) if !scope.protects(id)) {
            return false;
        }
        match value {
            l::Rvalue::Use(input, _) | l::Rvalue::UnaryOp(_, input) => {
                self.is_scalar(dest.ty.get()) && self.scalar_read(scope, input)
            }
            l::Rvalue::BinaryOp(_, left, right) => {
                self.is_scalar(dest.ty.get())
                    && self.scalar_read(scope, left)
                    && self.scalar_read(scope, right)
            }
            l::Rvalue::Ref(borrow) if matches!(borrow.place.kind, l::PlaceKind::Global(_)) => {
                promoted_str::literal(borrow, self.records).is_ok()
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values)
                if scope.readonly_field =>
            {
                values.is_empty()
                    && crate::scalar_core::unit_adt(adt)
                    && matches!(self.records.ty(dest.ty.get()), Ok(core_ir::Type::Unit))
            }
            l::Rvalue::Ref(borrow) if scope.readonly_field => {
                local_base(&borrow.place).is_some_and(|id| !scope.protects(id))
                    && (promoted_str::reborrow(borrow).is_ok()
                        || (matches!(borrow.kind, l::BorrowKind::Shared)
                            && matches!(
                                &borrow.place.kind,
                                l::PlaceKind::Local(_)
                                    | l::PlaceKind::Projection(_, l::Projection::Deref)
                            )
                            && matches!(
                                self.records.ty(borrow.place.ty.get()),
                                Ok(core_ir::Type::Record(_))
                            )
                            && crate::llbc_storage_plan::validate_unit_metadata(borrow).is_ok()))
                    && local_place_occurrences(&borrow.ptr_metadata, scope.owner) == 0
                    && local_place_occurrences(&borrow.ptr_metadata, scope.receiver) == 0
                    && scope
                        .views
                        .iter()
                        .all(|view| local_place_occurrences(&borrow.ptr_metadata, view.id) == 0)
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(variant), None), values)
                if self.host_comparison(scope).is_some() =>
            {
                values.is_empty()
                    && matches!(dest.ty.get(), l::Type::Adt(actual) if actual == adt)
                    && self.records.enums.constructor_tag(adt, *variant).is_ok()
            }
            // A reservation of a distinct owned local or one immediate field
            // still needs the independent typed storage and borrow check.
            l::Rvalue::Ref(borrow) => {
                let base = match &borrow.place.kind {
                    l::PlaceKind::Local(id) => Some(*id),
                    l::PlaceKind::Projection(base, l::Projection::Field(None, _)) => {
                        if let l::PlaceKind::Local(id) = base.kind {
                            Some(id)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                base.is_some_and(|id| !scope.protects(id))
                    && matches!(borrow.kind, l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut)
                    && !self.records.is_wire(borrow.place.ty.get())
                    && local_place_occurrences(&borrow.ptr_metadata, scope.owner) == 0
                    && local_place_occurrences(&borrow.ptr_metadata, scope.receiver) == 0
            }
            _ => false,
        }
    }

    fn scalar_read(&self, scope: &Window<'_>, operand: &l::Operand) -> bool {
        match operand {
            l::Operand::Const(value) => self.is_scalar(value.get().ty.get()),
            l::Operand::Read(_) => false,
            // A nonmoving scalar field observation may read the wire owner.
            l::Operand::Copy(place, _) => {
                self.is_scalar(place.ty.get())
                    && !scope.view_base(place)
                    && local_base(place) != Some(scope.receiver)
                    && (!scope.owner_dead || local_base(place) != Some(scope.owner))
            }
            l::Operand::Move(place) => {
                self.is_scalar(place.ty.get())
                    && local_base(place).is_some_and(|id| !scope.protects(id))
            }
        }
    }

    fn is_scalar(&self, ty: &l::Type) -> bool {
        use core_ir::Type;
        matches!(
            self.records.ty(ty),
            Ok(Type::UInt(_) | Type::Bool | Type::Unit | Type::Enum(_))
        )
    }
}

fn local_base(place: &l::Place) -> Option<l::Id> {
    match &place.kind {
        l::PlaceKind::Local(id) => Some(*id),
        l::PlaceKind::Global(_) => None,
        l::PlaceKind::Projection(base, _) => local_base(base),
    }
}

#[derive(Default)]
struct Uses {
    // Count original source occurrences and accepted syntactic occurrences
    // independently. Alternative control-flow paths contribute only once.
    locals: BTreeMap<l::Id, (usize, usize)>,
    control_flow: bool,
}

impl Uses {
    fn complete(&self) -> bool {
        self.locals
            .values()
            .all(|(seen, expected)| seen == expected)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Transition {
    Fallthrough,
    Complete,
    Terminated,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ViewState {
    Available,
    Moved,
    Retired,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Owner,
    Promoted,
}

#[derive(Clone, Copy)]
struct View<'a> {
    id: l::Id,
    place: &'a l::Place,
    origin: Origin,
    state: ViewState,
}

#[derive(Clone)]
struct Window<'a> {
    owner: l::Id,
    owner_dead: bool,
    receiver: l::Id,
    receiver_dead: bool,
    views: Vec<View<'a>>,
    readonly_field: bool,
}

impl<'window> Window<'window> {
    fn protects(&self, id: l::Id) -> bool {
        id == self.owner || id == self.receiver || self.views.iter().any(|view| view.id == id)
    }

    fn view_base(&self, place: &l::Place) -> bool {
        local_base(place).is_some_and(|id| self.views.iter().any(|view| view.id == id))
    }

    fn use_view(
        &mut self,
        uses: &mut Uses,
        place: &l::Place,
        occurrences: usize,
    ) -> Result<&mut View<'window>> {
        let Some(view) = self.views.iter_mut().find(|view| {
            view.state == ViewState::Available
                && matches!(place.kind,l::PlaceKind::Local(local) if local == view.id)
                && same_ref(view.place.ty.get(), place.ty.get())
        }) else {
            return Err("String view use requires its matching live local".into());
        };
        uses.locals
            .get_mut(&view.id)
            .expect("registered String view")
            .0 += occurrences;
        Ok(view)
    }
}
