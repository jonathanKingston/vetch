//! Match `|c| !(*c >= LOW && *c <= HIGH)`. Validate both branches and
//! require the second copy to read the same immutable callback argument.
use super::*;

impl Plan<'_> {
    pub(super) fn outside(&self, d: &l::Declaration, mut types: Vec<Value>) -> Result<Predicate> {
        types.extend([boolean(), boolean(), byte(), byte()]);
        let mut actual = self.steps(d, &types, 2).ok_or(TEST)?;
        normalize_switch(&mut actual, 8)?;
        let pass = &actual[8]["Switch"]["branches"][0];
        let high = byte_literal(&pass[3]["Assign"][1]["BinaryOp"][2])?;
        let low = byte_literal(&actual[7]["Assign"][1]["BinaryOp"][2])?;
        let l = |i| place(i, &types[i]);
        let proof = readonly_host_leaf::copy_u8(self.source)?;
        let value = copy(deref(l(3), &byte()), &proof);
        let flag = json!({"Untagged":{"kind":{"Bool":false},"ty":boolean()}});
        let compare = |dst, op: &str, src, n| {
            set(
                l(dst),
                json!({"BinaryOp":[
                    op, moved(l(src)), {"Const":int("U8",usize::from(n))}
                ]}),
            )
        };
        let expected = vec![
            live(0),
            live(3),
            set(l(3), json!({"Use":[moved(field(l(2),0,&types[3])),"No"]})),
            live(4),
            live(5),
            live(6),
            read(l(6), value.clone()),
            compare(5, "Ge", 6, low),
            json!({"Switch":{"data":{"scrutinee":{"Value":moved(l(5))},
                "branches":[[flag,1]],"fallback":0},"branches":[
                [dead(6),live(7),read(l(7),value),compare(4,"Le",7,high),dead(7)],
                [dead(6),read(l(4),json!({"Const":flag}))]
            ]}}),
            dead(5),
            set(l(0), json!({"UnaryOp":["Not", moved(l(4))]})),
            dead(4),
            dead(3),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if actual != expected {
            return Err(TEST.into());
        }
        Ok(Predicate::Outside(low, high))
    }
}
