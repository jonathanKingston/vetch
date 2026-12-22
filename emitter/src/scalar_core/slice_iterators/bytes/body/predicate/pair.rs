//! Match `|&b| b == first || b == second`. Only the false branch reads
//! the second capture. Both sides copy the same destructured byte.
use super::*;

impl Plan<'_> {
    pub(super) fn either_byte(
        &self,
        d: &l::Declaration,
        mut types: Vec<Value>,
        env: &Value,
    ) -> Result<Predicate> {
        types.extend([byte(), boolean(), byte(), byte(), byte(), byte()]);
        let mut actual = self.steps(d, &types, 2).ok_or(TEST)?;
        normalize_switch(&mut actual, 11)?;
        let l = |i| place(i, &types[i]);
        let proof = readonly_host_leaf::copy_u8(self.source)?;
        let capture = |index| {
            let borrowed = field(deref(l(1), env), index, &shared(&region(), &byte()));
            copy(deref(borrowed, &byte()), &proof)
        };
        let equal = |dest, left, right| {
            set(
                l(dest),
                json!({"BinaryOp":["Eq",moved(l(left)),moved(l(right))]}),
            )
        };
        let flag = |v: bool| json!({"Untagged":{"kind":{"Bool":v},"ty":boolean()}});
        let second = vec![
            dead(7),
            dead(6),
            live(8),
            read(l(8), copy(l(4), &proof)),
            live(9),
            read(l(9), capture(1)),
            equal(0, 8, 9),
            dead(9),
            dead(8),
            dead(5),
            dead(4),
            dead(3),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        let expected = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&types[3])),"No"]})),
            live(4),
            read(l(4), copy(deref(l(3), &byte()), &proof)),
            live(5),
            live(6),
            read(l(6), copy(l(4), &proof)),
            live(7),
            read(l(7), capture(0)),
            equal(5, 6, 7),
            json!({"Switch":{"data":{"scrutinee":{"Value":moved(l(5))},
                "branches":[[flag(false),1]],"fallback":0},"branches":[[],second]}}),
            dead(7),
            dead(6),
            read(l(0), json!({"Const":flag(true)})),
            dead(5),
            dead(4),
            dead(3),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if actual != expected {
            return Err(TEST.into());
        }
        Ok(Predicate::EitherByte)
    }
}
