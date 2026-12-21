//! A Rust char enters as one well-formed Unicode scalar. After checking
//! the closed set of predicate signatures, primitive Copy witnesses and
//! literals, the order-preserving scalar value can use the ordinary u32
//! switch, short-circuit, call and lifetime validators. No integer can be
//! converted back to a char through this subset.
use super::{Program, Result, args, l, nominals, slot};
use crate::scalar_core::{self, CallSignature, RecordContext, readonly_host_leaf as copy};
use core_ir::{self as c, Type, UInt, ValueId as Id};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const BAD: &str = "expected a closed character predicate";
const WORD: Type = Type::UInt(UInt::U32);

fn character() -> Value {
    json!({"Untagged":{"Scalar":"Char"}})
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn scalar() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn check(ok: bool) -> Result<()> {
    ok.then_some(()).ok_or_else(|| BAD.into())
}

/// Routing hint only. Predicates that also require integer arithmetic or
/// look-up tables are outside this scalar alphabet.
pub fn candidate(d: &l::Declaration) -> bool {
    d.signature["inputs"] == json!([character()])
        && d.signature["output"] == boolean()
        && d.body["Structured"]["locals"]["locals"]
            .as_array()
            .is_some_and(|slots| {
                slots
                    .iter()
                    .all(|p| p["ty"] == character() || p["ty"] == boolean())
            })
}

struct Erase<'a> {
    source: &'a l::Source,
    slots: &'a [Value],
    calls: BTreeSet<usize>,
}

impl Erase<'_> {
    fn place(&self, p: &mut Value) -> Result<()> {
        let i = id(&p["kind"]["Local"])?;
        check(*p == slot(i, self.slots.get(i).ok_or(BAD)?))?;
        if p["ty"] == character() {
            p["ty"] = scalar();
        }
        Ok(())
    }

    fn constant(&self, k: &mut Value) -> Result<()> {
        let ty = &k["Untagged"]["ty"];
        let kind = &k["Untagged"]["kind"];
        if ty == &character() {
            let ch = kind["Char"]
                .as_str()
                .and_then(|s| s.chars().next())
                .ok_or(BAD)?;
            check(*k == json!({"Untagged":{"ty":ty,"kind":{"Char":ch}}}))?;
            *k = json!({"Untagged":{"ty":scalar(),"kind":{"Integer":{"Unsigned":["U32",u32::from(ch).to_string()]}}}});
            Ok(())
        } else {
            let b = kind["Bool"].as_bool().ok_or(BAD)?;
            check(*k == json!({"Untagged":{"ty":boolean(),"kind":{"Bool":b}}}))
        }
    }

    fn operand(&self, o: &mut Value) -> Result<()> {
        check(o.as_object().is_some_and(|m| m.len() == 1))?;
        if let Some(k) = o.get_mut("Const") {
            self.constant(k)
        } else if let Some(place) = o.get_mut("Move") {
            self.place(place)
        } else if let Some(op) = o.get_mut("Copy") {
            let [place, witness] = op.as_array_mut().ok_or(BAD)?.as_mut_slice() else {
                return Err(BAD.into());
            };
            // Authenticate against the original type before the scalar
            // decoder discards the source witness.
            let proof = if place["ty"] == character() {
                copy::copy_char(self.source)?
            } else {
                copy::copy_bool(self.source)?
            };
            check(*witness == proof)?;
            self.place(place)
        } else {
            Err(BAD.into())
        }
    }

    fn expression(&self, e: &mut Value) -> Result<()> {
        check(e.as_object().is_some_and(|m| m.len() == 1))?;
        if let Some(op) = e.get_mut("Use") {
            check(op[1] == "Yes")?;
            self.operand(&mut op[0])
        } else if let Some(op) = e.get_mut("UnaryOp") {
            check(op[0] == "Not")?;
            self.operand(&mut op[1])
        } else if let Some(op) = e.get_mut("BinaryOp") {
            check(matches!(
                op[0].as_str(),
                Some("Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge")
            ))?;
            self.operand(&mut op[1])?;
            self.operand(&mut op[2])
        } else {
            Err(BAD.into())
        }
    }

    fn block(&mut self, b: &mut Value) -> Result<()> {
        for step in b["statements"].as_array_mut().ok_or(BAD)? {
            let k = &mut step["kind"];
            if matches!(k.as_str(), Some("Return" | "UnwindResume")) {
                continue;
            }
            check(k.as_object().is_some_and(|m| m.len() == 1))?;
            if k.get("StorageLive").is_some() || k.get("StorageDead").is_some() {
                continue;
            }
            if let Some(a) = k.get_mut("Assign") {
                let [dst, expr] = a.as_array_mut().ok_or(BAD)?.as_mut_slice() else {
                    return Err(BAD.into());
                };
                self.place(dst)?;
                self.expression(expr)?;
            } else if let Some(s) = k.get_mut("Switch") {
                self.operand(&mut s["data"]["scrutinee"]["Value"])?;
                for pair in s["data"]["branches"].as_array_mut().ok_or(BAD)? {
                    let [tag, _] = pair.as_array_mut().ok_or(BAD)?.as_mut_slice() else {
                        return Err(BAD.into());
                    };
                    self.constant(tag)?;
                }
                for branch in s["branches"].as_array_mut().ok_or(BAD)? {
                    self.block(branch)?;
                }
            } else if let Some(site) = k.get_mut("Call") {
                let c = &mut site["call"];
                let n = id(&c["func"]["Regular"]["kind"]["Fun"])?;
                check(
                    c["safety"] == "Inherit"
                        && c["func"]
                            == json!({"Regular":{"kind":{"Fun":n},"generics":args(json!([]))}}),
                )?;
                let [arg] = c["args"].as_array_mut().ok_or(BAD)?.as_mut_slice() else {
                    return Err(BAD.into());
                };
                self.operand(arg)?;
                self.place(&mut site["dest"])?;
                self.calls.insert(n);
            } else if let Some(info) = k.get_mut("Borrowck") {
                self.place(&mut info["FakeRead"])?;
            } else {
                return Err(BAD.into());
            }
        }
        Ok(())
    }
}

fn prepare(source: &l::Source, n: usize) -> Result<(Value, BTreeSet<usize>)> {
    let t = &source.translated;
    let d = nominals::function(source, n)?;
    check(
        t.fun_decls
            .get(n)
            .and_then(Option::as_ref)
            .is_some_and(|x| std::ptr::eq(x, d))
            && nominals::closed_local(d)
            && d.src == "Normal"
            && json!(d.generics) == nominals::binders(false)
            && d.signature == nominals::signature(&[&character()], &boolean())
            && d.item_meta.name.len() >= 2
            && d.item_meta.name[0].ident() == Some(t.crate_name.as_str())
            && d.item_meta
                .name
                .iter()
                .all(|p| matches!(p,l::PathPart::Ident{ident:(_,i)}if i==0)),
    )?;
    // Validate tuple arities and statement variants before editing a copy.
    let _: l::Body = serde_json::from_value(d.body.clone()).map_err(|_| BAD)?;
    let b = &d.body["Structured"];
    let original = b["locals"]["locals"].as_array().ok_or(BAD)?;
    check(
        b["locals"]["arg_count"] == 1
            && original.len() >= 2
            && original[0]["ty"] == boolean()
            && original[1]["ty"] == character()
            && original.iter().enumerate().all(|(i, p)| {
                p["index"] == i
                    && p["borrowck_constraints"] == json!([])
                    && p.get("drop_flag_for") == Some(&Value::Null)
                    && (p["ty"] == character() || p["ty"] == boolean())
            }),
    )?;
    let mut body = d.body.clone();
    let b = &mut body["Structured"];
    let mut pass = Erase {
        source,
        slots: original,
        calls: BTreeSet::new(),
    };
    pass.block(&mut b["body"])?;
    for p in b["locals"]["locals"].as_array_mut().ok_or(BAD)? {
        if p["ty"] == character() {
            p["ty"] = scalar();
        }
    }
    Ok((body, pass.calls))
}

fn wrapper(function: c::FunctionId) -> c::Function {
    c::Function {
        parameters: vec![Type::Str],
        result: Type::Bool,
        blocks: vec![c::Block {
            parameters: vec![(Id(0), Type::Str)],
            instructions: vec![
                c::Instruction {
                    result: Id(1),
                    operation: c::Operation::StrChar {
                        view: Id(0),
                        part: c::CharPart::Only,
                    },
                },
                c::Instruction {
                    result: Id(2),
                    operation: c::Operation::Call {
                        function,
                        arguments: vec![Id(1)],
                    },
                },
            ],
            terminator: c::Terminator::Return(Id(2)),
        }],
    }
}

pub(in crate::compilation) fn lower(
    source: &mut l::Source,
    roots: &[String],
    profile: c::PointerWidth,
) -> Result<Option<Program>> {
    let t = &source.translated;
    let selected = |d: &l::Declaration| {
        d.item_meta.is_local && d.src == "Normal" && d.item_meta.attr_info.public
    };
    let matches = |d: &l::Declaration, name: &str| {
        selected(d) && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    };
    if !t
        .fun_decls
        .iter()
        .flatten()
        .any(|d| selected(d) && candidate(d) && roots.iter().any(|r| matches(d, r)))
    {
        return Ok(None);
    }
    check(!t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern))?;
    let mut order = Vec::new();
    for name in roots {
        let mut ids = t.fun_decls.iter().flatten().filter(|d| matches(d, name));
        let d = ids.next().ok_or(BAD)?;
        check(ids.next().is_none() && candidate(d) && !order.contains(&d.def_id))?;
        order.push(d.def_id);
    }
    // Preserve public indices. Only the checked wrappers are exportable.
    let mut signatures = BTreeMap::new();
    let mut bodies = Vec::new();
    while bodies.len() < order.len() {
        let n = order[bodies.len()];
        let (body, callees) = prepare(source, n)?;
        let function = c::FunctionId(roots.len() + bodies.len());
        signatures.insert(
            n,
            CallSignature {
                function,
                parameters: vec![WORD],
                result: Type::Bool,
            },
        );
        bodies.push(body);
        for callee in callees {
            if !order.contains(&callee) {
                order.push(callee)
            }
        }
    }
    let mut functions = order
        .iter()
        .take(roots.len())
        .map(|n| wrapper(signatures[n].function))
        .collect::<Vec<_>>();
    let records = RecordContext {
        shared_profile: Some(profile),
        ..Default::default()
    };
    for (n, body) in order.into_iter().zip(bodies) {
        let d = source.translated.fun_decls[n].as_mut().ok_or(BAD)?;
        d.body = body;
        d.signature = nominals::signature(&[&scalar()], &boolean());
        functions.push(scalar_core::lower_raw(d, &signatures, &records)?);
    }
    Ok(Some(Program {
        functions,
        records: vec![],
        enums: vec![],
    }))
}
