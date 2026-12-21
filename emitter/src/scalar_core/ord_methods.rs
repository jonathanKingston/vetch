//! Recognize resolved u32 Ord calls and link private, typed Core functions.
//! Ordinary call lowering evaluates the original arguments exactly once, then
//! enters the helper. In particular clamp checks its bounds after all inputs.

use super::{CallSignature, Result, cleanup_free_call};
use crate::llbc as l;
use core_ir as c;
use serde_json::{Value, json};
use std::collections::BTreeMap;

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const IDENTITY: &str = "invalid u32 Ord method identity";
const SIGNATURE: &str = "invalid u32 Ord method signature or call";

#[derive(Clone, Copy)]
enum Method {
    Min,
    Max,
    Clamp,
}

impl Method {
    fn arity(self) -> usize {
        match self {
            Self::Min | Self::Max => 2,
            Self::Clamp => 3,
        }
    }

    fn lower(self) -> c::Function {
        use c::Comparison::{Greater, GreaterEqual, Less, LessEqual};
        fn edge(target: usize, args: &[usize]) -> c::Edge {
            c::Edge {
                target: c::BlockId(target),
                arguments: args.iter().copied().map(c::ValueId).collect(),
            }
        }
        // Each block uses fresh consecutive ids for its parameters, followed
        // by the condition. Values cross blocks only through typed edges.
        fn branch(
            ids: std::ops::Range<usize>,
            left: usize,
            op: c::Comparison,
            right: usize,
            yes: c::Edge,
            no: c::Edge,
        ) -> c::Block {
            let condition = c::ValueId(ids.end);
            c::Block {
                parameters: ids.map(|id| (c::ValueId(id), WORD)).collect(),
                instructions: vec![c::Instruction {
                    result: condition,
                    operation: c::Operation::Compare {
                        ty: WORD,
                        op,
                        left: c::ValueId(left),
                        right: c::ValueId(right),
                    },
                }],
                terminator: c::Terminator::Branch { condition, yes, no },
            }
        }
        fn ret(id: usize) -> c::Block {
            c::Block {
                parameters: vec![(c::ValueId(id), WORD)],
                instructions: vec![],
                terminator: c::Terminator::Return(c::ValueId(id)),
            }
        }
        let blocks = match self {
            Self::Min | Self::Max => {
                let op = if matches!(self, Self::Min) {
                    LessEqual
                } else {
                    GreaterEqual
                };
                vec![branch(0..2, 0, op, 1, edge(1, &[0]), edge(1, &[1])), ret(3)]
            }
            Self::Clamp => vec![
                // (x, low, high) -> trap if low > high.
                branch(0..3, 1, Greater, 2, edge(1, &[]), edge(2, &[0, 1, 2])),
                c::Block {
                    parameters: vec![],
                    instructions: vec![],
                    terminator: c::Terminator::Trap(c::Trap::Explicit),
                },
                // (x, low, high) -> low if x < low, else min(x, high).
                branch(4..7, 4, Less, 5, edge(4, &[5]), edge(3, &[4, 6])),
                branch(8..10, 8, Greater, 9, edge(4, &[9]), edge(4, &[8])),
                ret(11),
            ],
        };
        c::Function {
            parameters: vec![WORD; self.arity()],
            result: WORD,
            blocks,
        }
    }
}

fn ident(part: &l::PathPart, expected: &str) -> bool {
    matches!(part, l::PathPart::Ident { ident: (name, id) } if name == expected && id == 0)
}

fn indexed(source: &l::Translated, key: Value, path: &Value) -> bool {
    let Some(entries) = source.item_names.as_array() else {
        return false;
    };
    let mut found = entries
        .iter()
        .filter(|entry| entry["key"] == key || &entry["value"] == path);
    found
        .next()
        .is_some_and(|entry| entry["key"] == key && &entry["value"] == path)
        && found.next().is_none()
}

fn signature(ty: &Value, arity: usize) -> Value {
    json!({"is_unsafe":false, "abi":"Rust", "is_variadic":false,
        "inputs":vec![ty; arity], "output":ty})
}

// The trait slot, impl slot, method owner and item index must all name this
// same concrete implementation. No name-only or default-method fallback.
fn identity(
    source: &l::Translated,
    decl: &l::Declaration,
    name: &str,
    arity: usize,
    word: &Value,
    args: &Value,
) -> Option<()> {
    let meta = &decl.item_meta;
    let [root, cmp, impls, l::PathPart::Other(block), item] = meta.name.as_slice() else {
        return None;
    };
    let site = &decl.src["TraitImpl"];
    let trait_id = usize::try_from(site["trait_ref"]["id"].as_u64()?).ok()?;
    let impl_id = usize::try_from(site["impl_ref"]["id"].as_u64()?).ok()?;
    let slot = usize::try_from(site["item_id"].as_u64()?).ok()?;
    let ord = source.trait_decls.get(trait_id)?.as_ref()?;
    let [krate, module, trait_name] = ord.item_meta.name.as_slice() else {
        return None;
    };
    let method = ord.details.get("methods")?.get(slot)?;
    let implementations = source.trait_impls.as_ref()?;
    let implementation = implementations.get(impl_id)?;
    let target = implementation["methods"].get(slot)?;
    let params = json!({"regions":[], "types":[], "const_generics":[], "trait_clauses":[],
        "outlives":[], "trait_type_constraints":[]});
    let binding = json!({"id":trait_id, "generics":{
        "regions":[], "types":[word], "const_generics":[], "trait_refs":[]
    }});
    let owner = json!({"Impl":{"Trait":{
        "impl_id":impl_id,"is_negative":false,
        "impl_trait":{"Untagged":{"kind":"TraitImplBlock","params":params,"skip_binder":binding}}
    }}});
    let trait_path = json!([{"Ident":["core",0]}, {"Ident":["cmp",0]}, {"Ident":["Ord",0]}]);
    let impl_path =
        json!([{"Ident":["core",0]}, {"Ident":["cmp",0]}, {"Ident":["impls",0]}, owner]);
    let mut path = impl_path.as_array()?.clone();
    path.push(json!({"Ident":[name,0]}));
    let tag = json!({"TraitMethod":[trait_id,slot]});
    (!meta.is_local
        && !meta.is_extern
        && meta.attr_info.public
        && meta.opacity == "Foreign"
        && meta.lang_item.is_none()
        && meta.diagnostic_item.is_null()
        && ident(root, "core")
        && ident(cmp, "cmp")
        && ident(impls, "impls")
        && ident(item, name)
        && block == &owner
        && json!(decl.generics) == params
        && decl.body == "Opaque"
        && decl.src
            == json!({"TraitImpl":{
                "impl_ref":{"id":impl_id,"generics":args}, "trait_ref":binding,
                "item_id":slot,"reuses_default":false
            }})
        && ord.def_id == trait_id
        && !ord.item_meta.is_local
        && !ord.item_meta.is_extern
        && ord.item_meta.attr_info.public
        && ord.item_meta.opacity == "Foreign"
        && ord.item_meta.diagnostic_item == "Ord"
        && ident(krate, "core")
        && ident(module, "cmp")
        && ident(trait_name, "Ord")
        && method["kind"] == tag
        && method["skip_binder"]["name"] == name
        && method["skip_binder"]["signature"]
            == signature(&json!({"Untagged":{"TypeVar":{"Free":0}}}), arity)
        && implementation["def_id"] == impl_id
        && implementation["item_meta"]["is_local"] == false
        && implementation["item_meta"]["is_extern"] == false
        && implementation["item_meta"]["opacity"] == "Foreign"
        && implementation["item_meta"]["name"] == impl_path
        && implementation["src"] == "Normal"
        && implementation["generics"] == params
        && implementation["is_unsafe"] == false
        && implementation["is_negative"] == false
        && implementation["impl_trait"] == binding
        && target["kind"] == tag
        && target["skip_binder"] == json!({"id":decl.def_id,"generics":args})
        && implementations
            .iter()
            .filter(|entry| entry["def_id"] == impl_id)
            .count()
            == 1
        && source
            .trait_decls
            .iter()
            .flatten()
            .filter(|t| t.def_id == trait_id)
            .count()
            == 1
        && indexed(source, json!({"TraitDecl":trait_id}), &trait_path)
        && indexed(source, json!({"TraitImpl":impl_id}), &impl_path)
        && indexed(source, json!({"Fun":decl.def_id}), &Value::Array(path)))
    .then_some(())
}

#[derive(Default)]
pub(crate) struct Methods(BTreeMap<l::Id, Method>);

impl Methods {
    pub(crate) fn discover(
        &mut self,
        source: &l::Translated,
        call: &l::CallStatement,
    ) -> Result<bool> {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        let Some(decl) = source.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(false);
        };
        let [root, cmp, impls, _, item] = decl.item_meta.name.as_slice() else {
            return Ok(false);
        };
        if root.ident() != Some("core")
            || cmp.ident() != Some("cmp")
            || impls.ident() != Some("impls")
        {
            return Ok(false);
        }
        let Some(name) = item.ident() else {
            return Ok(false);
        };
        let method = match name {
            "min" => Method::Min,
            "max" => Method::Max,
            "clamp" => Method::Clamp,
            _ => return Ok(false),
        };
        let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
        let args = json!({"regions":[], "types":[], "const_generics":[], "trait_refs":[]});
        if decl.def_id != id || identity(source, decl, name, method.arity(), &word, &args).is_none()
        {
            return Err(IDENTITY.into());
        }
        if decl.signature != signature(&word, method.arity())
            || call.call.safety != "Inherit"
            || json!(reference.generics) != args
            || !call.dest.ty.get().unsigned("U32")
            || call.call.args.len() != method.arity()
            || !call.call.args.iter().all(|arg| arg.ty().unsigned("U32"))
        {
            return Err(SIGNATURE.into());
        }
        cleanup_free_call(call)?;
        self.0.insert(id, method);
        Ok(true)
    }

    // Append after all source functions so exported and private source indices
    // keep their meaning. Repeated calls to one declaration share a helper.
    pub(crate) fn link(
        self,
        first: usize,
        calls: &mut BTreeMap<l::Id, CallSignature>,
    ) -> Result<Vec<c::Function>> {
        if first + self.0.len() > 256 {
            return Err("scalar function budget exceeded".into());
        }
        let mut helpers = vec![];
        for (id, method) in self.0 {
            let body = method.lower();
            let signature = CallSignature {
                function: c::FunctionId(first + helpers.len()),
                parameters: body.parameters.clone(),
                result: body.result,
            };
            if calls.insert(id, signature).is_some() {
                return Err(IDENTITY.into());
            }
            helpers.push(body);
        }
        Ok(helpers)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(value: u32) -> c::Value {
        c::Value::UInt {
            ty: c::UInt::U32,
            value: value.into(),
        }
    }

    #[test]
    fn ord_helpers_agree_at_unsigned_boundaries_and_trap_on_inverted_bounds() {
        let inputs = [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX - 1, u32::MAX];
        for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
            let min = Method::Min.lower().validate(profile).unwrap();
            let max = Method::Max.lower().validate(profile).unwrap();
            let clamp = Method::Clamp.lower().validate(profile).unwrap();
            for x in inputs {
                for low in inputs {
                    assert_eq!(min.execute(&[word(x), word(low)]), Ok(word(x.min(low))));
                    assert_eq!(max.execute(&[word(x), word(low)]), Ok(word(x.max(low))));
                    for high in inputs {
                        let expected = if low > high {
                            Err(c::ExecutionError::Trap(c::Trap::Explicit))
                        } else {
                            Ok(word(x.clamp(low, high)))
                        };
                        assert_eq!(clamp.execute(&[word(x), word(low), word(high)]), expected);
                    }
                }
            }
        }
    }
}
