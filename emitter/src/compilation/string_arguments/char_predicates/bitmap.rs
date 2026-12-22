//! A complete guarded operation, never a general u128 value. A standalone
//! mask must return false without effects on non-ASCII input. The shared
//! ASCII branch of both this mask and the table predicate must read a
//! local named literal, shift one by the same char, mask and compare to zero.
use super::*;
use c::{Block, BlockId, Comparison, Edge, Instruction, Operation as Op, Terminator, WordOp};

pub(super) fn wide() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U128"}}}})
}

fn constant(n: u128) -> Value {
    json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U128",n.to_string()]}},"ty":wide()}}})
}

#[derive(Default)]
pub(super) struct Seen {
    blocks: BTreeSet<usize>,
    statements: BTreeSet<usize>,
}

impl Seen {
    pub(super) fn kinds<'a>(&mut self, block: &'a Value, length: usize) -> Result<Vec<&'a Value>> {
        let stmts = block["statements"].as_array().ok_or(BAD)?;
        check(stmts.len() == length && self.blocks.insert(id(&block["id"])?))?;
        stmts
            .iter()
            .map(|s| {
                check(self.statements.insert(id(&s["id"])?))?;
                Ok(&s["kind"])
            })
            .collect()
    }
}

pub(super) fn literal(source: &l::Source, index: usize) -> Result<u128> {
    let t = &source.translated;
    let g = t
        .global_decls
        .get(index)
        .and_then(Option::as_ref)
        .ok_or(BAD)?;
    check(
        g.def_id == index
            && g.global_kind == "NamedConst"
            && g.ty == wide()
            && t.global_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == index)
                .count()
                == 1,
    )?;
    let init = scalar_core::const_items::initializer(t, g).map_err(|_| BAD)?;
    check(
        nominals::closed_local(init)
            && init.item_meta.has_errors == Some(false)
            && init.item_meta.name.len() >= 2
            && init.item_meta.name[0].ident() == Some(t.crate_name.as_str())
            && std::ptr::eq(
                nominals::function(source, init.def_id).map_err(|_| BAD)?,
                init,
            ),
    )?;
    nominals::unit(source, &g.ptr_metadata["Untagged"]["ty"]).map_err(|_| BAD)?;
    let _: l::Body = serde_json::from_value(init.body.clone()).map_err(|_| BAD)?;
    let b = &init.body["Structured"];
    let [out] = b["locals"]["locals"].as_array().ok_or(BAD)?.as_slice() else {
        return Err(BAD.into());
    };
    check(
        b["bound_body_regions"] == 0
            && b["locals"]["arg_count"] == 0
            && out["index"] == 0
            && out["ty"] == wide()
            && out["mutable"] == true
            && out["borrowck_constraints"] == json!([])
            && out.get("drop_flag_for") == Some(&Value::Null),
    )?;
    let steps = Seen::default().kinds(&b["body"], 3)?;
    let literal = &steps[1]["Assign"][1]["Use"][0]["Const"]["Untagged"];
    let mask = literal["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<u128>().ok())
        .ok_or(BAD)?;
    check(
        steps
            == [
                &json!({"StorageLive":0}),
                &json!({"Assign":[slot(0,out),{"Use":[constant(mask),"Yes"]}]}),
                &json!("Return"),
            ],
    )?;
    Ok(mask)
}

pub(super) fn validate(pass: &mut Erase<'_>, block: &Value) -> Result<u128> {
    let slots = pass.slots;
    check(
        slots.len() == 8
            && slots[2]["ty"] == boolean()
            && loan(&slots[3]["ty"])
            && slots[4..7].iter().all(|p| p["ty"] == wide())
            && slots[7]["ty"] == character()
            && slots
                .iter()
                .enumerate()
                .all(|(i, p)| p["mutable"] == (i != 1)),
    )?;
    let place = |i| slot(i, &slots[i]);
    let mut seen = Seen::default();
    let steps = seen.kinds(block, 23)?;
    check(
        steps[..3]
            == [
                &json!({"StorageLive":0}),
                &json!({"StorageLive":2}),
                &json!({"StorageLive":3}),
            ]
            && pass.ascii_call(steps[3], steps[4])? == (3, 2),
    )?;
    seen.kinds(&steps[4]["Call"]["on_unwind"], 2)?;

    let arms = &steps[5]["Switch"]["branches"];
    let no = json!({"Untagged":{"kind":{"Bool":false},"ty":boolean()}});
    check(
        arms.as_array().is_some_and(|a| a.len() == 2)
            && *steps[5]
                == json!({"Switch":{"data":{"scrutinee":{"Value":{"Move":place(2)}},
            "branches":[[no,1]],"fallback":0},"branches":arms}}),
    )?;
    seen.kinds(&arms[0], 0)?;
    // Both early return and if/else produce this path. The consumed
    // guard dies immediately before or after the literal assignment.
    let otherwise = seen.kinds(&arms[1], 5)?;
    let guard_end = json!({"StorageDead":2});
    let assign = json!({"Assign":[place(0),{"Use":[{"Const":no},"Yes"]}]});
    check(
        *otherwise[0] == json!({"StorageDead":3})
            && (otherwise[1..3] == [&guard_end, &assign]
                || otherwise[1..3] == [&assign, &guard_end])
            && *otherwise[3] == json!({"StorageDead":1})
            && *otherwise[4] == "Return",
    )?;

    let index = id(&steps[16]["Assign"][1]["BinaryOp"][1]["Read"]["kind"]["Global"]["id"])?;
    let read =
        json!({"Read":{"kind":{"Global":{"id":index,"generics":args(json!([]))}},"ty":wide()}});
    let witness = copy::copy_char(pass.source).map_err(|_| BAD)?;
    check(
        steps[6..]
            == [
                &json!({"StorageDead":3}),
                &json!({"StorageLive":4}),
                &json!({"StorageLive":5}),
                &json!({"StorageLive":6}),
                &json!({"StorageLive":7}),
                &json!({"Assign":[place(7),{"Use":[{"Copy":[place(1),witness]},"Yes"]}]}),
                &json!({"Assign":[place(6),{"UnaryOp":[{"Cast":wide()["Untagged"]},{"Move":place(7)}]}]}),
                &json!({"StorageDead":7}),
                &json!({"Assign":[place(5),{"BinaryOp":[{"Shl":"Panic"},constant(1),{"Move":place(6)}]}]}),
                &json!({"StorageDead":6}),
                &json!({"Assign":[place(4),{"BinaryOp":["BitAnd",read,{"Move":place(5)}]}]}),
                &json!({"StorageDead":5}),
                &json!({"Assign":[place(0),{"BinaryOp":["Ne",{"Move":place(4)},constant(0)]}]}),
                &json!({"StorageDead":4}),
                &json!({"StorageDead":2}),
                &json!({"StorageDead":1}),
                &json!("Return"),
            ],
    )?;
    literal(pass.source, index)
}

// The ASCII guard dominates the array access and both checked shifts.
// The four limbs are ordered from low bits to high bits. See AsciiScalar.Bitmap.guarded.
pub(super) fn lower(mask: u128, tables: Option<tables::Tables>) -> c::Function {
    let number = |value: u32| {
        Op::Literal(c::Value::UInt {
            ty: UInt::U32,
            value: value.into(),
        })
    };
    let instruction = |n, operation| Instruction {
        result: Id(n),
        operation,
    };
    let cmp = |op, left, right| Op::Compare {
        ty: WORD,
        op,
        left,
        right,
    };
    let word = |op, left, right| Op::Word32 { op, left, right };
    let entry = Block {
        parameters: vec![(Id(0), WORD)],
        instructions: vec![
            instruction(1, number(127)),
            instruction(2, cmp(Comparison::LessEqual, Id(0), Id(1))),
        ],
        terminator: Terminator::Branch {
            condition: Id(2),
            yes: Edge {
                target: BlockId(1),
                arguments: vec![Id(0)],
            },
            no: Edge {
                target: BlockId(2),
                arguments: if tables.is_some() {
                    vec![Id(0)]
                } else {
                    vec![]
                },
            },
        },
    };
    let mut instructions = Vec::new();
    let mut emit = |op| {
        let next = 4 + instructions.len();
        instructions.push(instruction(next, op));
        Id(next)
    };
    let limbs = (0..4)
        .map(|i| emit(number((mask >> (32 * i)) as u32)))
        .collect();
    let table = emit(Op::Array {
        element: UInt::U32,
        values: limbs,
    });
    let five = emit(number(5));
    let index = emit(word(WordOp::Shr, Id(3), five));
    let index = emit(Op::Cast {
        value: index,
        target: UInt::Usize,
    });
    let limb = emit(Op::ArrayGet {
        array: table,
        index,
    });
    let low = emit(number(31));
    let bit = emit(word(WordOp::And, Id(3), low));
    let selected = emit(word(WordOp::Shr, limb, bit));
    let one = emit(number(1));
    let value = emit(word(WordOp::And, selected, one));
    let zero = emit(number(0));
    let result = emit(cmp(Comparison::NotEqual, value, zero));
    let yes = Block {
        parameters: vec![(Id(3), WORD)],
        instructions,
        terminator: Terminator::Return(result),
    };
    let mut blocks = vec![entry, yes];
    if let Some(tables) = tables {
        lookup::append(&mut blocks, result.0 + 1, tables);
    } else {
        blocks.push(Block {
            parameters: vec![],
            instructions: vec![instruction(
                result.0 + 1,
                Op::Literal(c::Value::Bool(false)),
            )],
            terminator: Terminator::Return(Id(result.0 + 1)),
        });
    }
    c::Function {
        parameters: vec![WORD],
        result: Type::Bool,
        blocks,
    }
}
