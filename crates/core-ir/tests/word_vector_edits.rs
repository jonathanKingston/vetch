use core_ir::word_vectors::{Action, Edit, Effect, Element, Entry, Step};
use core_ir::{
    ExecutionError, FunctionId, Host, HostCapability, HostFailure, PointerWidth, Trap, UInt, Value,
};

fn borrow(index: usize, writable: bool) -> Step {
    Step::Borrow { index, writable }
}

#[test]
fn rejects_stale_authority_and_non_scalar_slots() {
    let plan = |steps, result| Edit::new(vec![Element::U32], steps, result);
    assert!(plan(vec![Step::Read, borrow(0, true)], None).is_none());
    assert!(
        plan(
            vec![borrow(0, true), borrow(0, false), Step::Store(0)],
            None
        )
        .is_none()
    );
    assert!(plan(vec![borrow(0, true), Step::Store(1)], None).is_none());
    assert!(plan(vec![borrow(0, true), Step::Store(usize::MAX)], None).is_none());
    assert!(plan(vec![borrow(0, true), Step::Store(0)], Some(2)).is_none());
    assert!(plan(vec![borrow(0, true)], Some(usize::MAX)).is_none());

    // Valid scalar slots, but a mismatched element type. The typed host
    // contract must reject a word being stored in a boolean vector.
    let edit = plan(vec![borrow(0, true), Step::Store(0)], None).unwrap();
    assert!(
        Entry::typed(
            "put".into(),
            Action::Edit(edit),
            Element::Bool,
            PointerWidth::Bits64
        )
        .is_err()
    );
}

fn word(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

struct SingleSlot {
    value: Value,
    events: Vec<Effect>,
}

impl Host for SingleSlot {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        let zero = Value::UInt {
            ty: UInt::Usize,
            value: 0,
        };
        Ok(match capability.name.as_str() {
            "word_vec_length" => {
                assert!(args.is_empty());
                self.events.push(Effect::Length);
                Value::UInt {
                    ty: UInt::Usize,
                    value: 1,
                }
            }
            "word_vec_element" => {
                assert_eq!(args, &[zero]);
                self.events.push(Effect::Read);
                self.value.clone()
            }
            "word_vec_store" => {
                assert_eq!(args, &[zero, word(9)]);
                self.events.push(Effect::Store);
                self.value = args[1].clone();
                Value::Unit
            }
            _ => unreachable!(),
        })
    }
}

#[test]
fn edits_preserve_copied_values_and_committed_writes_on_both_profiles() {
    use Effect::{Length, Read, Store};
    // let before = v[0]; v[0] = 9; let _ = &mut v[j]; before
    let edit = Edit::new(
        vec![Element::U32, Element::U32],
        vec![
            borrow(0, true),
            Step::Read,
            Step::Literal(word(9)),
            Step::Store(4),
            borrow(1, true),
        ],
        Some(3),
    )
    .unwrap();
    for width in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let entry = Entry::new("edit".into(), Action::Edit(edit.clone()), width).unwrap();
        let unit = entry.core();
        for (i, j, result, after, events) in [
            (0, 0, Ok(word(4)), 9, vec![Length, Read, Store, Length]),
            (
                0,
                1,
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds)),
                9,
                vec![Length, Read, Store, Length],
            ),
            (
                1,
                0,
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds)),
                4,
                vec![Length],
            ),
        ] {
            let mut host = SingleSlot {
                value: word(4),
                events: vec![],
            };
            let actual = unit.execute_with_host(
                FunctionId(0),
                &[word(i), word(j)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            assert_eq!(actual, result);
            assert_eq!(host.value, word(after));
            assert_eq!(host.events, events);
        }
    }
}
