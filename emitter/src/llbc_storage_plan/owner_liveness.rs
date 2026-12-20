//! Source-owned storage epochs, not a new Core heap/lifetime mechanism.
//! Ending/restarting a local cannot revive references to its older allocation.
use super::*;
#[derive(Clone, Copy)]
struct Owner {
    local: l::Id,
    construction: usize,
}
pub(super) struct OwnerLiveness {
    owned: BTreeSet<l::Id>,
    active: BTreeMap<l::Id, usize>,
    references: BTreeMap<l::Id, Owner>,
}
fn root(place: &l::Place) -> Option<l::Id> {
    match &place.kind {
        l::PlaceKind::Local(id) => Some(*id),
        l::PlaceKind::Projection(base, _) => root(base),
        l::PlaceKind::Global(_) => None,
    }
}
fn operand(place: &l::Operand) -> Option<&l::Place> {
    match place {
        l::Operand::Move(p) | l::Operand::Copy(p, _) => Some(p),
        l::Operand::Const(_) | l::Operand::Read(_) => None,
    }
}
fn inputs(value: &l::Rvalue) -> Vec<&l::Place> {
    match value {
        l::Rvalue::Use(v, _) | l::Rvalue::UnaryOp(_, v) => operand(v).into_iter().collect(),
        l::Rvalue::BinaryOp(_, a, b) => [operand(a), operand(b)].into_iter().flatten().collect(),
        l::Rvalue::Ref(b) => vec![&b.place],
        l::Rvalue::Aggregate(_, values) => values.iter().filter_map(operand).collect(),
        l::Rvalue::Discriminant(p) => vec![p],
    }
}
impl OwnerLiveness {
    pub(super) fn new(locals: &BTreeMap<l::Id, Shape>) -> Self {
        Self {
            owned: locals
                .iter()
                .filter_map(|(&id, shape)| matches!(shape, Shape::Record(_)).then_some(id))
                .collect(),
            active: BTreeMap::new(),
            references: BTreeMap::new(),
        }
    }
    pub(super) fn has_live_owner(&self, local: l::Id) -> bool {
        self.active.contains_key(&local)
    }

    pub(super) fn finish_owned_return(&mut self, owner: l::Id) -> Result<()> {
        if self.references.values().any(|loan| loan.local == owner) {
            return Err("owned storage return requires all loans to have ended".into());
        }
        self.active
            .remove(&owner)
            .map(|_| ())
            .ok_or_else(|| "owned storage return requires a live constructed owner".into())
    }

    pub(super) fn check(&self, statement: &l::Statement) -> Result<()> {
        let places: Vec<_> = match &statement.kind {
            l::StatementKind::Assign(dest, value) => inputs(value)
                .into_iter()
                .chain(matches!(dest.kind, l::PlaceKind::Projection(..)).then_some(dest))
                .collect(),
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => vec![place],
            l::StatementKind::Call(call) => call
                .call
                .args
                .iter()
                .filter_map(operand)
                .chain(matches!(call.dest.kind, l::PlaceKind::Projection(..)).then_some(&call.dest))
                .collect(),
            _ => vec![],
        };
        for place in places {
            if let Some(owner) = root(place).and_then(|id| self.references.get(&id))
                && self.active.get(&owner.local) != Some(&owner.construction)
            {
                return Err("storage reference outlives its owned local".into());
            }
        }
        Ok(())
    }
    pub(super) fn observe(&mut self, position: usize, statement: &l::Statement) -> Result<()> {
        match &statement.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                self.active.remove(id);
                self.references.remove(id);
            }
            l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Adt(_, None, None), _),
            ) if matches!(dest.kind,l::PlaceKind::Local(id) if self.owned.contains(&id)) => {
                let l::PlaceKind::Local(id) = dest.kind else {
                    unreachable!()
                };
                self.active.insert(id, position);
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) => {
                let l::PlaceKind::Local(destination) = dest.kind else {
                    return Err("storage loan requires a local destination".into());
                };
                let owner = if let Some(id) = root(&borrow.place) {
                    if self.owned.contains(&id) {
                        Some(Owner {
                            local: id,
                            construction: *self
                                .active
                                .get(&id)
                                .ok_or("storage borrow requires a live constructed owner")?,
                        })
                    } else {
                        self.references.get(&id).copied()
                    }
                } else {
                    None
                };
                self.references.remove(&destination);
                if let Some(owner) = owner {
                    self.references.insert(destination, owner);
                }
            }
            l::StatementKind::Drop { place, .. } => {
                if let l::PlaceKind::Local(id) = place.kind {
                    self.active.remove(&id);
                }
            }
            l::StatementKind::Call(call) => {
                if matches!(call.dest.kind, l::PlaceKind::Local(id) if self.owned.contains(&id)) {
                    let l::PlaceKind::Local(id) = call.dest.kind else {
                        unreachable!()
                    };
                    self.active.insert(id, position);
                }
                for argument in &call.call.args {
                    if let l::Operand::Move(p) = argument
                        && matches!(p.ty.get(), l::Type::Ref(..))
                        && let l::PlaceKind::Local(id) = p.kind
                    {
                        self.references.remove(&id);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn u32_type() -> l::Untagged<l::Type> {
        serde_json::from_value(
            serde_json::json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}),
        )
        .unwrap()
    }
    fn field(reference: l::Id) -> l::Place {
        serde_json::from_value(serde_json::json!({"kind":{"Projection":[{"kind":{"Projection":[{"kind":{"Local":reference},"ty":{"Untagged":{"Ref":[{"Body":1},{"Untagged":{"Adt":{"id":1,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":null}}},"Mut"]}}},"Deref"]},"ty":{"Untagged":{"Adt":{"id":1,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":null}}}},{"Field":[null,0]}]},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}})).unwrap()
    }
    fn read(reference: l::Id) -> l::Statement {
        l::Statement {
            kind: l::StatementKind::Assign(
                l::Place {
                    kind: l::PlaceKind::Local(0),
                    ty: u32_type(),
                },
                l::Rvalue::Use(l::Operand::Move(field(reference)), serde_json::json!("Yes")),
            ),
        }
    }
    fn fixture() -> OwnerLiveness {
        OwnerLiveness {
            owned: BTreeSet::from([3]),
            active: BTreeMap::from([(3, 4)]),
            references: BTreeMap::from([(
                6,
                Owner {
                    local: 3,
                    construction: 4,
                },
            )]),
        }
    }
    #[test]
    fn ending_owner_invalidates_field_reads_fake_reads_and_call_inputs() {
        let mut state = fixture();
        state.check(&read(6)).unwrap();
        state
            .observe(
                9,
                &l::Statement {
                    kind: l::StatementKind::StorageDead(3),
                },
            )
            .unwrap();
        assert!(state.check(&read(6)).is_err());
        let write = l::Statement {
            kind: l::StatementKind::Assign(
                field(6),
                l::Rvalue::Use(
                    l::Operand::Const(l::Untagged::Untagged(l::Constant {
                        kind: l::ConstantKind::Integer(l::IntegerConstant::Unsigned(
                            "U32".into(),
                            "0".into(),
                        )),
                        ty: u32_type(),
                    })),
                    serde_json::json!("Yes"),
                ),
            ),
        };
        assert!(state.check(&write).is_err());
        assert!(
            state
                .check(&l::Statement {
                    kind: l::StatementKind::Borrowck(l::Borrowck::FakeRead(field(6)))
                })
                .is_err()
        );
        let call:l::Statement=serde_json::from_value(serde_json::json!({"kind":{"Call":{"call":{"func":{"Regular":{"kind":{"Fun":1},"generics":{}}},"args":[{"Move":{"kind":{"Projection":[{"kind":{"Local":6},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}},{"Field":[null,0]}]},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}}}],"safety":"Inherit"},"dest":{"kind":{"Local":0},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}},"on_unwind":{"statements":[]}}}})).unwrap();
        assert!(state.check(&call).is_err());
    }
    #[test]
    fn restarting_storage_or_constructing_a_new_value_never_revives_old_capture() {
        let mut state = fixture();
        state
            .observe(
                10,
                &l::Statement {
                    kind: l::StatementKind::StorageDead(3),
                },
            )
            .unwrap();
        state
            .observe(
                11,
                &l::Statement {
                    kind: l::StatementKind::StorageLive(3),
                },
            )
            .unwrap();
        assert!(state.check(&read(6)).is_err());
        let record = serde_json::json!({"id":1,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":null});
        let constructor:l::Statement=serde_json::from_value(serde_json::json!({"kind":{"Assign":[{"kind":{"Local":3},"ty":{"Untagged":{"Adt":record}}},{"Aggregate":[{"Adt":[record,null,null]},[{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","7"]}},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}}}},{"Const":{"Untagged":{"kind":{"Bool":false},"ty":{"Untagged":{"Scalar":"Bool"}}}}}]]}]}})).unwrap();
        state.observe(12, &constructor).unwrap();
        assert!(state.check(&read(6)).is_err());
        let capture:l::Statement=serde_json::from_value(serde_json::json!({"kind":{"Assign":[{"kind":{"Local":7},"ty":{"Untagged":{"Ref":[{"Body":1},{"Untagged":{"Adt":record}},"Mut"]}}},{"Ref":{"place":{"kind":{"Local":3},"ty":{"Untagged":{"Adt":record}}},"kind":"Mut","ptr_metadata":null}}]}})).unwrap();
        state.observe(13, &capture).unwrap();
        state.check(&read(7)).unwrap();
    }
    #[test]
    fn ending_another_local_and_external_parameter_references_are_unchanged() {
        let mut state = fixture();
        state
            .observe(
                9,
                &l::Statement {
                    kind: l::StatementKind::StorageDead(4),
                },
            )
            .unwrap();
        state.check(&read(6)).unwrap();
        state.check(&read(1)).unwrap();
    }
}
