//! A fresh Filter moves into count. Its closure receives &&u8 by RustCall
//! and copies that byte before an optional in-range shift and comparison.
use super::*;
use core_ir::WordOp;

const TEST: &str = "byte filter requires a byte comparison with an optional checked shift";

impl Plan<'_> {
    pub(in crate::scalar_core::slice_iterators::bytes) fn filter_root(
        &self,
        d: &l::Declaration,
        start: &Value,
        apply: &Value,
        count: &Value,
        adapter: usize,
    ) -> Result<()> {
        let (iter_call, filter_call) = self.calls(d, start, apply)?;
        let count_call = self
            .context(d)
            .and_then(|c| c.normalized(count))
            .ok_or(BAD)?;
        let bytes = slice(&byte());
        let input = shared(&region(), &bytes);
        let iterator = iter(self.iter, &region(), &byte());
        let owner = closure(self.env, &[region(), region()]);
        let output = super::super::filter::filtered(adapter, &iterator, &owner);
        let types = [
            usize_type(),
            input.clone(),
            output,
            iterator,
            input,
            owner.clone(),
        ];
        let l = |n| place(n, &types[n]);
        let metadata = project(l(1), json!("PtrMetadata"), &usize_type());
        let loan = json!({"Ref":{"place":deref(l(1),&bytes),"kind":"Shared","ptr_metadata":{"Read":metadata}}});
        let capture = json!({"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},[]]});
        let expected = vec![
            live(0),
            live(2),
            live(3),
            live(4),
            set(l(4), loan),
            call(l(3), &iter_call, &[moved(l(4))]),
            dead(4),
            live(5),
            set(l(5), capture),
            call(l(2), &filter_call, &[moved(l(3)), moved(l(5))]),
            dead(5),
            dead(3),
            call(l(0), &count_call, &[moved(l(2))]),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if self.steps(d, &types, 1).ok_or(BAD)? != expected {
            return Err(BAD.into());
        }
        Ok(())
    }

    pub(in crate::scalar_core::slice_iterators::bytes) fn filter_predicate(
        &self,
        d: &l::Declaration,
    ) -> Result<FilterPredicate> {
        let n = d.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(TEST)?
            .len();
        if !(5..=7).contains(&n) {
            return Err(TEST.into());
        }
        let arg = shared(&region(), &shared(&region(), &byte()));
        let env = closure(self.env, &[free(0), free(1)]);
        let receiver = borrow(&region(), &env, "Mut");
        let bundle = tuple(self.tuple, &[&shared(&free(2), &shared(&free(1), &byte()))]);
        let mut types = vec![boolean(), receiver, bundle, arg];
        types.resize(n, byte());
        let actual = self.steps(d, &types, 2).ok_or(TEST)?;
        let l = |n| place(n, &types[n]);
        let byte_place = deref(deref(l(3), &shared(&region(), &byte())), &byte());
        let proof = readonly_host_leaf::copy_u8(self.source)?;
        let mut expected = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&types[3])),"No"]})),
            live(4),
        ];

        // |&&b| b copies the byte into its own binding. |b| **b reads
        // directly from the argument. Neither form retains a reference.
        let binding = read(l(4), copy(byte_place.clone(), &proof));
        let (left, value) = if n > 5 && actual.get(4) == Some(&binding) {
            expected.extend([binding, live(5)]);
            (5, l(4))
        } else {
            (4, byte_place)
        };
        let shift = match n - left {
            1 => {
                expected.push(read(l(left), copy(value, &proof)));
                None
            }
            2 => {
                let input = left + 1;
                expected.extend([live(input), read(l(input), copy(value, &proof))]);
                let binary = &actual.get(expected.len()).ok_or(TEST)?["Assign"][1]["BinaryOp"];
                let shift = checked_shift(binary).ok_or(TEST)?;
                expected.extend([
                    set(
                        l(left),
                        json!({"BinaryOp":[binary[0],moved(l(input)),binary[2]]}),
                    ),
                    dead(input),
                ]);
                Some(shift)
            }
            _ => return Err(TEST.into()),
        };
        let compare = &actual.get(expected.len()).ok_or(TEST)?["Assign"][1]["BinaryOp"];
        let op = comparison(&compare[0]).ok_or(TEST)?;
        let limit = literal(compare, "Unsigned").ok_or(TEST)?;
        let right = json!({"Const":int("U8",usize::from(limit))});
        expected.push(set(
            l(0),
            json!({"BinaryOp":[compare[0],moved(l(left)),right]}),
        ));
        expected.extend((1..=left).rev().map(dead));
        expected.push(json!("Return"));
        if expected != actual {
            return Err(TEST.into());
        }
        Ok(FilterPredicate { op, shift, limit })
    }
}

fn literal(binary: &Value, sign: &str) -> Option<u8> {
    binary[2]["Const"]["Untagged"]["kind"]["Integer"][sign][1]
        .as_str()?
        .parse()
        .ok()
}

fn checked_shift(binary: &Value) -> Option<(WordOp, u8)> {
    let op = if binary[0] == json!({"Shr":"Panic"}) {
        WordOp::Shr
    } else if binary[0] == json!({"Shl":"Panic"}) {
        WordOp::Shl
    } else {
        return None;
    };
    let value = &binary[2]["Const"]["Untagged"];
    let (n, expected) = if value["kind"]["Integer"]["Signed"][0] == "I32" {
        let n = literal(binary, "Signed")?;
        (
            n,
            json!({"Untagged":{"kind":{"Integer":{"Signed":["I32",n.to_string()]}},
            "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"I32"}}}}}}),
        )
    } else {
        let width = value["kind"]["Integer"]["Unsigned"][0].as_str()?;
        if !matches!(width, "U8" | "U32" | "Usize") {
            return None;
        }
        let n = literal(binary, "Unsigned")?;
        (n, int(width, usize::from(n)))
    };
    (u32::from(n) < u8::BITS && binary[2] == json!({"Const":expected})).then_some((op, n))
}
