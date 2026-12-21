//! Match `|c| !(*c >= LOW && *c <= HIGH)`. Validate both branches and
//! require the second copy to read the same immutable callback argument.
use super::*;

// Keep each arm's operations, dropping only source annotations.
fn arm(block: &Value) -> Option<Vec<Value>> {
    if block
        .as_object()?
        .keys()
        .any(|k| !matches!(k.as_str(), "id" | "span" | "statements"))
    {
        return None;
    }
    block["statements"]
        .as_array()?
        .iter()
        .map(|step| {
            if step
                .as_object()?
                .keys()
                .any(|k| !matches!(k.as_str(), "id" | "span" | "comments_before" | "kind"))
            {
                return None;
            }
            step.get("kind").cloned()
        })
        .collect()
}

impl Plan<'_> {
    pub(super) fn outside(&self, d: &l::Declaration, mut types: Vec<Value>) -> Result<Predicate> {
        types.extend([boolean(), boolean(), byte(), byte()]);
        let mut actual = self.steps(d, &types, 2).ok_or(TEST)?;
        let arms = actual
            .get_mut(8)
            .and_then(|s| s.pointer_mut("/Switch/branches"))
            .and_then(Value::as_array_mut)
            .ok_or(TEST)?;
        let [pass, fail] = arms.as_mut_slice() else {
            return Err(TEST.into());
        };
        *pass = Value::Array(arm(pass).ok_or(TEST)?);
        *fail = Value::Array(arm(fail).ok_or(TEST)?);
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
