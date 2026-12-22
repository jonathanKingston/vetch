//! A Rust char enters as one well-formed Unicode scalar. After checking
//! the closed set of predicate signatures, primitive Copy witnesses and
//! literals, the order-preserving scalar value can use the ordinary u32
//! switch, short-circuit, call and lifetime validators. No integer can be
//! converted back to a char through this subset.
use super::{Program, Result, args, l, nominals, slot};
use crate::scalar_core::{
    self, CallSignature, RecordContext, ranges::evidence, readonly_host_leaf as copy,
};
use core_ir::{self as c, Type, UInt, ValueId as Id};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

mod bitmap;
mod lookup;
mod tables;
mod trie;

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
fn loan(ty: &Value) -> bool {
    ty["Untagged"]["Ref"][1] == character()
}
fn supported(ty: &Value) -> bool {
    *ty == character() || *ty == boolean() || loan(ty) || *ty == bitmap::wide()
}
fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| BAD.into())
}
fn check(ok: bool) -> Result<()> {
    ok.then_some(()).ok_or_else(|| BAD.into())
}

/// Routing hint only. A wide temporary commits the predicate to the
/// separately checked, guarded literal mask operation.
pub fn candidate(d: &l::Declaration) -> bool {
    d.signature["inputs"] == json!([character()])
        && d.signature["output"] == boolean()
        && d.body["Structured"]["locals"]["locals"]
            .as_array()
            .is_some_and(|slots| trie::candidate(d) || slots.iter().all(|p| supported(&p["ty"])))
}

struct Erase<'a> {
    source: &'a l::Source,
    slots: &'a [Value],
    calls: BTreeSet<usize>,
    receivers: BTreeSet<usize>,
    regions: usize,
}

impl Erase<'_> {
    fn place(&self, p: &mut Value) -> Result<()> {
        let i = id(&p["kind"]["Local"])?;
        check(*p == slot(i, self.slots.get(i).ok_or(BAD)?) && !loan(&p["ty"]))?;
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

    // The receiver is an immediate shared borrow of the char argument.
    // Its only use must be the standard non-escaping, non-panicking method.
    fn ascii_call(&mut self, borrow: &Value, next: &Value) -> Result<(usize, usize)> {
        self.ascii_call_with_cleanup(borrow, next, &[1])
    }

    fn ascii_call_with_cleanup(
        &mut self,
        borrow: &Value,
        next: &Value,
        dead: &[usize],
    ) -> Result<(usize, usize)> {
        let a = &borrow["Assign"];
        let receiver = id(&a[0]["kind"]["Local"])?;
        let tmp = slot(receiver, self.slots.get(receiver).ok_or(BAD)?);
        let input = slot(1, &self.slots[1]);
        let metadata = &a[1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        nominals::unit(self.source, metadata).map_err(|_| BAD)?;
        let unit = json!({"Const":{"Untagged":{"ty":metadata,"kind":{"Adt":[null,[]]}}}});
        let reference = |r: Value| json!({"Untagged":{"Ref":[r,character(),"Shared"]}});
        let region = id(&tmp["ty"]["Untagged"]["Ref"][0]["Body"])?;
        check(
            self.receivers.insert(receiver)
                && region < self.regions
                && tmp["ty"] == reference(json!({"Body":region}))
                && *borrow
                    == json!({"Assign":[tmp,{"Ref":{"place":input,"kind":"Shared","ptr_metadata":unit}}]}),
        )?;

        let call = &next["Call"];
        let method = &call["call"]["func"]["Regular"];
        let n = id(&method["kind"]["Fun"])?;
        let t = &self.source.translated;
        let d = nominals::function(self.source, n).map_err(|_| BAD)?;
        let path = evidence::foreign(
            &d.item_meta,
            "core::char::methods::impl::is_ascii",
            None,
            Some("char_is_ascii"),
        )
        .ok_or(BAD)?;
        evidence::indexed(t, json!({"Fun":n}), &path).ok_or(BAD)?;
        check(
            t.fun_decls
                .get(n)
                .and_then(Option::as_ref)
                .is_some_and(|f| std::ptr::eq(f, d))
                && path[3]
                    == json!({"Impl":{"Ty":{"params":nominals::binders(false),
                "skip_binder":character(),"kind":"InherentImplBlock"}}})
                && d.src == json!({"InherentImpl":{"self_ty":character()}})
                && d.body == "Opaque"
                && json!(d.generics) == nominals::binders(true)
                && d.signature
                    == nominals::signature(&[&reference(json!({"Var":{"Free":0}}))], &boolean()),
        )?;

        let call_region = id(&method["generics"]["regions"][0]["Body"])?;
        let dest = &call["dest"];
        let out = id(&dest["kind"]["Local"])?;
        let unwind = &call["on_unwind"];
        let cleanup = unwind["statements"].as_array().ok_or(BAD)?;
        check(
            call_region < self.regions
                && call_region != region
                && dest["ty"] == boolean()
                && *dest == slot(out, self.slots.get(out).ok_or(BAD)?)
                && cleanup.len() == dead.len() + 1
                && cleanup
                    .iter()
                    .zip(dead)
                    .all(|(s, n)| s["kind"] == json!({"StorageDead":n}))
                && cleanup[dead.len()]["kind"] == "UnwindResume"
                && *next
                    == json!({"Call":{"dest":dest, "on_unwind":unwind,
                "call":{"func":{"Regular":{"kind":{"Fun":n},"generics":args(json!([{"Body":call_region}]))}},
                "safety":"Inherit","args":[{"Move":tmp}]}}}),
        )?;

        Ok((receiver, out))
    }

    // Keep the slot and its storage edges, carrying the scalar read instead.
    fn ascii(&mut self, borrow: &mut Value, next: &mut Value) -> Result<()> {
        let (receiver, out) = self.ascii_call(borrow, next)?;
        let dest = slot(out, &self.slots[out]);
        let temp = json!({"kind":{"Local":receiver},"ty":scalar()});
        let scalar_input = json!({"kind":{"Local":1},"ty":scalar()});
        // The incoming checked scalar is exactly the Rust code point.
        let limit = json!({"Const":{"Untagged":{"ty":scalar(),
            "kind":{"Integer":{"Unsigned":["U32","127"]}}}}});
        *borrow = json!({"Assign":[temp,{"Use":[{"Move":scalar_input},"Yes"]}]});
        *next = json!({"Assign":[dest,{"BinaryOp":["Le",{"Move":temp},limit]}]});
        Ok(())
    }

    fn block(&mut self, b: &mut Value) -> Result<()> {
        let mut steps = b["statements"].as_array_mut().ok_or(BAD)?.iter_mut();
        while let Some(step) = steps.next() {
            let k = &mut step["kind"];
            if matches!(k.as_str(), Some("Return" | "UnwindResume")) {
                continue;
            }
            check(k.as_object().is_some_and(|m| m.len() == 1))?;
            if k.get("StorageLive").is_some() || k.get("StorageDead").is_some() {
                continue;
            }
            if k["Assign"][1].get("Ref").is_some() {
                self.ascii(k, &mut steps.next().ok_or(BAD)?["kind"])?;
            } else if let Some(a) = k.get_mut("Assign") {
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

enum Prepared {
    Scalar(Value),
    Bitmap(u128, Option<tables::Tables>),
}

fn prepare(source: &l::Source, n: usize) -> Result<(Prepared, BTreeSet<usize>)> {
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
    let is_trie = trie::candidate(d);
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
                    && (is_trie || supported(&p["ty"]))
            }),
    )?;
    let mut pass = Erase {
        source,
        slots: original,
        calls: BTreeSet::new(),
        receivers: BTreeSet::new(),
        regions: id(&b["bound_body_regions"])?,
    };
    if is_trie {
        check(d.item_meta.has_errors == Some(false))?;
        let path = Value::Array(
            d.item_meta
                .name
                .iter()
                .map(|part| json!({"Ident":[part.ident(),0]}))
                .collect(),
        );
        evidence::indexed(t, json!({"Fun":n}), &path).ok_or(BAD)?;
        let (mask, tables) = trie::validate(&mut pass, &b["body"]).map_err(|_| BAD)?;
        return Ok((Prepared::Bitmap(mask, Some(tables)), pass.calls));
    }
    if original.iter().any(|p| p["ty"] == bitmap::wide()) {
        check(d.item_meta.has_errors == Some(false))?;
        let mask = bitmap::validate(&mut pass, &b["body"])?;
        return Ok((Prepared::Bitmap(mask, None), pass.calls));
    }
    let mut body = d.body.clone();
    let b = &mut body["Structured"];
    pass.block(&mut b["body"])?;
    for p in b["locals"]["locals"].as_array_mut().ok_or(BAD)? {
        if loan(&p["ty"]) {
            check(pass.receivers.remove(&id(&p["index"])?))?;
            p["ty"] = scalar();
        } else if p["ty"] == character() {
            p["ty"] = scalar();
        }
    }
    Ok((Prepared::Scalar(body), pass.calls))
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
    source: &l::Source,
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
        functions.push(match body {
            Prepared::Bitmap(mask, tables) => bitmap::lower(mask, tables),
            Prepared::Scalar(body) => {
                // Erase only the selected body. Other checked frontend probes
                // retain the same immutable source and original evidence.
                let d = source.translated.fun_decls[n].as_ref().ok_or(BAD)?;
                let erased = l::Declaration {
                    def_id: d.def_id,
                    item_meta: d.item_meta.clone(),
                    generics: d.generics.clone(),
                    signature: nominals::signature(&[&scalar()], &boolean()),
                    src: d.src.clone(),
                    body,
                };
                scalar_core::lower_raw(&erased, &signatures, &records)?
            }
        });
    }
    Ok(Some(Program {
        functions,
        records: vec![],
        enums: vec![],
    }))
}
