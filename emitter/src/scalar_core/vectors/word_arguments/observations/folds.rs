//! Check the complete borrowed reduction. Bind the standard iterator state
//! and Option item, then account for every use of those private places.
use super::*;
use evidence::{adapter_type, enumerated, nominal};

pub(super) fn action(
    intrinsics: &Intrinsics,
    source: &l::Source,
    d: &l::Declaration,
    rows: &[&Value],
    is_slice: bool,
) -> Result<Action> {
    let weighted = is_slice && rows.len() == 45;
    let (regions, outer, at, inner) = if weighted {
        (85, 45, 20, 32)
    } else {
        (35, 22, 12, 19)
    };
    if rows.len() != outer || rows[at].as_object().is_none_or(|o| o.len() != 1) {
        return Err(INVALID.into());
    }
    let steps = kinds(&rows[at]["Loop"])?;
    if steps.len() != inner {
        return Err(INVALID.into());
    }
    let t = &source.translated;
    let option = l::option_schema::identify(source)?.ok_or(INVALID)?;
    let adapter = if weighted {
        Some((
            adapter_type(t, &rows[14]["Call"]["dest"]["ty"], "enumerate").ok_or(INVALID)?,
            pointer(rows[12]),
            pointer(rows[14]),
            pointer(rows[16]),
        ))
    } else {
        None
    };
    let slice_into = (is_slice && !weighted).then(|| pointer(rows[8]));
    let iter =
        slice_iterators::checked_chain(t, regions, option, adapter, slice_into, pointer(steps[5]))
            .ok_or(INVALID)?;
    if weighted {
        slice_method(
            source,
            rows[31],
            byte_slices::Intrinsic::Length,
            &word(),
            region(84),
        )?;
    }
    let owner = if is_slice {
        slice(&word())
    } else {
        origins::vector_into(intrinsics, t, iter, pointer(rows[8])).ok_or(INVALID)?;
        vector(intrinsics.vector.ok_or(INVALID)?, word())
    };
    let iterator = |n| origins::iterator(iter, region(n), &word());
    let state = |n| {
        if let Some((id, ..)) = adapter {
            nominal(id, &iterator(n))
        } else {
            iterator(n)
        }
    };
    let item = |n| {
        if weighted {
            enumerated(&shared(&word(), n))
        } else {
            shared(&word(), n)
        }
    };
    let reserve = |n| loan(&state(n + 1), region(n), "Mut");
    let (types, immutable, cleanup) = if weighted {
        (
            vec![
                word(),
                shared(&owner, 1),
                word(),
                state(4),
                state(5),
                iterator(6),
                shared(&owner, 7),
                state(8),
                nominal(option, &item(12)),
                reserve(15),
                reserve(17),
                size(),
                shared(&word(), 19),
                word(),
                word(),
                word(),
                size(),
                word(),
                word(),
                word(),
                word(),
                size(),
                shared(&owner, 20),
                word(),
            ],
            &[1, 11, 12][..],
            &[23, 18, 17, 1][..],
        )
    } else {
        (
            vec![
                word(),
                shared(&owner, 1),
                word(),
                state(3),
                shared(&owner, 4),
                state(5),
                nominal(option, &item(8)),
                reserve(11),
                reserve(13),
                shared(&word(), 15),
                word(),
                word(),
            ],
            &[1, 9][..],
            &[11, 1][..],
        )
    };
    let mutable = (0..types.len())
        .map(|n| !immutable.contains(&n))
        .collect::<Vec<_>>();
    check_layout(
        d,
        &types,
        &mutable,
        regions as u32,
        nominals::signature(&[&input(&owner)], &word()),
        true,
    )?;
    let local = |n| slot(n, &types[n]);
    let invoke =
        |row: &Value, to, from| invocation(row, local(to), json!([{"Move":local(from)}]), cleanup);
    let copy = readonly_host_leaf::copy_u32(source)?;

    // Standard IntoIterator acquisition and checked accumulator initialization.
    let mut expected = vec![live(0)];
    if weighted {
        expected.extend([live(17), live(18), live(23)])
    } else {
        expected.push(live(11))
    }
    let zero =
        json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","0"]}},"ty":word()}}});
    expected.extend([
        live(2),
        json!({"Assign":[local(2),{"Use":[zero,"Yes"]}]}),
        json!({"Borrowck":{"FakeRead":local(2)}}),
        live(3),
        live(4),
    ]);
    if weighted {
        expected.extend([
            live(5),
            live(6),
            reborrow(local(6), local(1), &owner),
            invoke(rows[12], 5, 6)?,
            dead(6),
            invoke(rows[14], 4, 5)?,
            dead(5),
            invoke(rows[16], 3, 4)?,
        ]);
    } else {
        let proof = origins::shared_copy(t, rows[7], &owner, 17).ok_or(INVALID)?;
        expected.extend([copied(local(4), local(1), &proof), invoke(rows[8], 3, 4)?]);
    }

    // Every successful iteration advances exactly once before the body. The
    // absent arm exits immediately; the Some arm exposes one shared u32.
    let cursor = if weighted { 7 } else { 5 };
    let next = cursor + 1;
    let unit = &steps[3]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
    let loan = local(next + 1);
    let temporary = local(next + 2);
    if !canonical_unit(source, unit) || steps[7].as_object().is_none_or(|o| o.len() != 1) {
        return Err(INVALID.into());
    }
    slice_iterators::match_next(&json!({"kind":steps[7]}), &local(next)).ok_or(INVALID)?;
    let mut body = vec![
        live(next),
        live(next + 1),
        live(next + 2),
        borrowed(temporary.clone(), local(cursor), "Mut", unit),
        borrowed(
            loan,
            deref(temporary, &state(if weighted { 57 } else { 22 })),
            "TwoPhaseMut",
            unit,
        ),
        invoke(steps[5], next, next + 1)?,
        dead(next + 1),
        steps[7].clone(),
    ];
    let payload = |n| project(local(next), json!({"Field":[1,0]}), &item(n));
    if weighted {
        let index = project(payload(74), json!({"Field":[null,0]}), &size());
        let element = project(payload(76), json!({"Field":[null,1]}), &shared(&word(), 77));
        let proof = origins::shared_copy(t, steps[11], &word(), 79).ok_or(INVALID)?;
        let size_copy = readonly_host_leaf::copy_usize(source)?;
        body.extend([
            live(11),
            copied(local(11), index, &size_copy),
            live(12),
            copied(local(12), element, &proof),
            live(13),
            live(14),
            copied(local(14), deref(local(12), &word()), &copy),
            live(15),
            live(16),
            copied(local(16), local(11), &size_copy),
            cast(local(15), local(16)),
            dead(16),
            checked("Mul", local(17), local(14), local(15), &copy),
            moved(local(13), local(17)),
            dead(15),
            dead(14),
            checked("Add", local(18), local(2), local(13), &copy),
            moved(local(2), local(18)),
            dead(13),
            dead(12),
            dead(11),
        ]);
    } else {
        let proof = origins::shared_copy(t, steps[9], &word(), 33).ok_or(INVALID)?;
        body.extend([
            live(9),
            copied(local(9), payload(31), &proof),
            live(10),
            copied(local(10), deref(local(9), &word()), &copy),
            checked("Add", local(11), local(2), local(10), &copy),
            moved(local(2), local(11)),
            dead(10),
            dead(9),
        ]);
    }
    body.extend([dead(next + 2), dead(next), json!({"Continue":0})]);
    if steps.iter().copied().ne(&body) {
        return Err(INVALID.into());
    }

    expected.extend([
        dead(4),
        live(cursor),
        moved(local(cursor), local(3)),
        rows[at].clone(),
        dead(next + 2),
        dead(next),
        dead(cursor),
        dead(3),
    ]);
    if weighted {
        expected.extend([
            live(19),
            copied(local(19), local(2), &copy),
            live(20),
            live(21),
            live(22),
            reborrow(local(22), local(1), &owner),
            invoke(rows[31], 21, 22)?,
            dead(22),
            cast(local(20), local(21)),
            dead(21),
            checked("Add", local(23), local(19), local(20), &copy),
            moved(local(0), local(23)),
            dead(20),
            dead(19),
            dead(2),
            dead(23),
            dead(18),
            dead(17),
        ]);
    } else {
        expected.extend([copied(local(0), local(2), &copy), dead(2), dead(11)]);
    }
    expected.extend([dead(1), json!("Return")]);
    if rows.iter().copied().ne(&expected) {
        return Err(INVALID.into());
    }
    Ok(Action::Observe(Observation::Sum {
        weighted,
        add_length: weighted,
    }))
}
