//! Admit only the checked literal constructor immediately consumed by PanicFmt.
use super::{RecordContext, Result, l, local_place_occurrences, promoted_str};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Targets {
    text: l::Id,
    constructor: l::Id,
    panic: l::Id,
    sites: usize,
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Plan(BTreeMap<l::Id, Targets>);

fn target(call: &l::Call) -> &l::FunctionRef {
    let l::Function::Regular(reference) = &call.func;
    reference
}

fn id(call: &l::Call) -> l::Id {
    let l::FunctionKind::Fun(id) = target(call).kind;
    id
}

fn path(meta: &l::ItemMeta, expected: &[&str]) -> bool {
    meta.name.len() == expected.len()
        && meta
            .name
            .iter()
            .zip(expected)
            .all(|(part, name)| {
                matches!(part, l::PathPart::Ident { ident: (text, id) } if text == name && id == 0)
            })
}

fn constructor_candidate(meta: &l::ItemMeta) -> bool {
    matches!(meta.name.as_slice(), [root, module, _, name]
        if root.ident() == Some("core") && module.ident() == Some("fmt")
            && name.ident() == Some("from_str"))
}

fn foreign(meta: &l::ItemMeta, lang_item: Option<&str>) -> bool {
    !meta.is_local
        && !meta.is_extern
        && meta.opacity == "Foreign"
        && meta.attr_info.public
        && meta.lang_item.as_deref() == lang_item
        && meta.diagnostic_item.is_null()
}

fn formals(name: Option<&str>, variance: &str, mutability: &str, late_bound: bool) -> Value {
    json!({
        "regions": [{"index":0,"name":name,"variance":variance,"mutability":mutability,"late_bound":late_bound}],
        "types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
    })
}

fn arguments(adt_id: l::Id, region: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":adt_id,"generics":{
        "regions":[region],"types":[],"const_generics":[],"trait_refs":[]},"builtin":null}}})
}

fn validate_standard_targets(
    constructor: &l::Declaration,
    panic: &l::Declaration,
    args: &l::TypeDeclaration,
    string_id: l::Id,
) -> Result<()> {
    let args_formals = formals(Some("'a"), "Covariant", "Shared", false);
    if !path(&args.item_meta, &["core", "fmt", "Arguments"])
        || !foreign(&args.item_meta, Some("FormatArguments"))
        || args.src != "Normal"
        || args.kind != "Opaque"
        || args.ptr_metadata != "None"
        || serde_json::to_value(&args.generics).ok() != Some(args_formals)
    {
        return Err("literal panic requires the exact standard formatting arguments type".into());
    }
    let ctor_formals = formals(Some("'a"), "Unknown", "Unknown", false);
    let formal_args = arguments(args.def_id, json!({"Var":{"Free":0}}));
    let ctor_impl = json!({"Impl":{"Ty":{"params":ctor_formals,"skip_binder":
        arguments(args.def_id, json!({"Var":{"Bound":[0,0]}})),"kind":"InherentImplBlock"}}});
    let static_str = json!({"Untagged":{"Ref":["Static",{"Untagged":{"Adt":{
        "id":string_id,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]},"builtin":"Str"}}},"Shared"]}});
    if !constructor_candidate(&constructor.item_meta)
        || !matches!(&constructor.item_meta.name[2], l::PathPart::Other(witness) if *witness == ctor_impl)
        || !foreign(&constructor.item_meta, None)
        || constructor.body != "Opaque"
        || serde_json::to_value(&constructor.generics).ok() != Some(ctor_formals)
        || constructor.src != json!({"InherentImpl":{"self_ty":formal_args}})
        || constructor.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[static_str],"output":formal_args})
    {
        return Err("literal panic requires the exact standard from_str declaration".into());
    }
    let panic_formals = formals(None, "Covariant", "Unknown", true);
    if !path(&panic.item_meta, &["core", "panicking", "panic_fmt"])
        || !foreign(&panic.item_meta, Some("PanicFmt"))
        || panic.body != "Opaque"
        || panic.src != "Normal"
        || serde_json::to_value(&panic.generics).ok() != Some(panic_formals)
        || panic.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[formal_args],"output":{"Untagged":"Never"}})
    {
        return Err("literal panic requires the exact standard PanicFmt declaration".into());
    }
    Ok(())
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn move_place(call: &l::Call) -> Option<&l::Place> {
    match call.args.as_slice() {
        [l::Operand::Move(place)] => Some(place),
        _ => None,
    }
}

fn body_region(region: &Value, limit: u64) -> bool {
    region.as_object().is_some_and(|o| o.len() == 1)
        && region["Body"].as_u64().is_some_and(|id| id < limit)
}

fn one_body_region(generics: &l::Generics, limit: u64) -> bool {
    generics.len() == 4
        && ["types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| generics.get(*key).is_some_and(Vec::is_empty))
        && matches!(generics.get("regions").map(Vec::as_slice), Some([region]) if body_region(region, limit))
}

struct Witness<'a, 's> {
    original: &'a Value,
    body: &'a l::StructuredBody,
    locals: BTreeMap<l::Id, &'a l::Local>,
    limit: u64,
    parameters: usize,
    source: &'s l::Source,
    declarations: &'a BTreeMap<l::Id, &'s l::Declaration>,
    records: &'a RecordContext<'s>,
}

impl Witness<'_, '_> {
    fn harmless_unwind(&self, block: &Value) -> bool {
        let Some((last, markers)) = block["statements"].as_array().and_then(|s| s.split_last())
        else {
            return false;
        };
        last["kind"] == "UnwindResume"
            && markers.iter().all(|s| {
                let kind = &s["kind"];
                kind.as_object().is_some_and(|o| o.len() == 1)
                    && kind["StorageDead"]
                        .as_u64()
                        .and_then(|id| l::Id::try_from(id).ok())
                        .is_some_and(|id| self.locals.contains_key(&id))
            })
    }

    fn checked_unwind(&self, cleanup: &Value) -> Result<bool> {
        if self.harmless_unwind(cleanup) {
            return Ok(true);
        }
        super::optional_drops::check_result_only_unwind(
            self.body,
            self.records,
            self.limit,
            cleanup,
        )
    }

    fn check_pair(
        &self,
        call: &l::CallStatement,
        constructor: &l::Declaration,
        statements: &[l::Statement],
        originals: &[Value],
        position: usize,
    ) -> Result<(l::Id, Targets)> {
        let shape_error = || {
            "literal panic requires one adjacent promoted string constructor and terminal PanicFmt"
                .to_string()
        };
        let [
            l::Statement {
                kind: l::StatementKind::Panic(panic),
            },
        ] = &statements[position + 1..]
        else {
            return Err(shape_error());
        };
        let [
            l::Statement {
                kind: l::StatementKind::StorageLive(args_live),
            },
            l::Statement {
                kind: l::StatementKind::StorageLive(text_live),
            },
            l::Statement {
                kind: l::StatementKind::Assign(text_destination, l::Rvalue::Ref(borrow)),
            },
            _,
        ] = &statements[position.checked_sub(3).ok_or_else(shape_error)?..=position]
        else {
            return Err(shape_error());
        };
        let (Some(args_use), Some(text_use)) = (move_place(&panic.call), move_place(&call.call))
        else {
            return Err(shape_error());
        };
        if args_live == text_live
            || *args_live <= self.parameters
            || *text_live <= self.parameters
            || local(&call.dest) != Some(*args_live)
            || local(args_use) != Some(*args_live)
            || local(text_destination) != Some(*text_live)
            || local(text_use) != Some(*text_live)
        {
            return Err("literal panic temporaries must each have exactly one checked use".into());
        }
        let l::Type::Adt(args_adt) = call.dest.ty.get() else {
            return Err(shape_error());
        };
        let Some(args_local) = self.locals.get(args_live) else {
            return Err(shape_error());
        };
        if !matches!(args_local.ty.get(), l::Type::Adt(adt) if adt == args_adt)
            || !matches!(args_use.ty.get(), l::Type::Adt(adt) if adt == args_adt)
            || args_adt.builtin.is_some()
            || !one_body_region(&args_adt.generics, self.limit)
            || ![&call.call, &panic.call].iter().all(|call| {
                call.safety == "Inherit" && one_body_region(&target(call).generics, self.limit)
            })
        {
            return Err("literal panic requires exactly typed local and call regions".into());
        }
        let l::Type::Ref(referent_region, pointee, l::Mutability::Shared) =
            text_destination.ty.get()
        else {
            return Err(shape_error());
        };
        let l::Type::Adt(text_adt) = pointee.get() else {
            return Err(shape_error());
        };
        if !body_region(referent_region, self.limit)
            || !matches!(borrow.place.ty.get(), l::Type::Adt(adt) if adt == text_adt)
            || ![self.locals.get(text_live).ok_or_else(shape_error)?.ty.get(), text_use.ty.get()].iter().all(|ty|
                matches!(ty, l::Type::Ref(region, inner, l::Mutability::Shared)
                    if region == referent_region && matches!(inner.get(), l::Type::Adt(adt) if adt == text_adt)))
        {
            return Err("literal panic requires the original static string borrow".into());
        }
        promoted_str::literal(borrow, self.records)?;
        let decl = self
            .source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == args_adt.id)
            .ok_or("literal panic requires its formatting arguments declaration")?;
        let panic_target = self
            .declarations
            .get(&id(&panic.call))
            .ok_or("literal panic requires its PanicFmt declaration")?;
        validate_standard_targets(constructor, panic_target, decl, text_adt.id)?;
        let type_candidates = self
            .source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|d| {
                path(&d.item_meta, &["core", "fmt", "Arguments"])
                    || d.item_meta.lang_item.as_deref() == Some("FormatArguments")
            });
        let panic_candidates = self.declarations.values().filter(|d| {
            path(&d.item_meta, &["core", "panicking", "panic_fmt"])
                || d.item_meta.lang_item.as_deref() == Some("PanicFmt")
        });
        if type_candidates.count() != 1
            || panic_candidates.count() != 1
            || self
                .declarations
                .values()
                .filter(|d| constructor_candidate(&d.item_meta))
                .count()
                != 1
        {
            return Err("literal panic requires unique standard formatting declarations".into());
        }
        if !self.checked_unwind(&originals[position]["kind"]["Call"]["on_unwind"])?
            || !self.checked_unwind(&originals[position + 1]["kind"]["Panic"]["on_unwind"])?
        {
            return Err("literal panic refuses observable or unclassified unwind effects".into());
        }
        Ok((
            *args_live,
            Targets {
                text: *text_live,
                constructor: constructor.def_id,
                panic: panic_target.def_id,
                sites: 0,
            },
        ))
    }

    fn walk(&self, block: &l::Block, raw: &Value, plan: &mut Plan) -> Result<()> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original literal panic block")?;
        if originals.len() != block.statements.len() {
            return Err("literal panic source statement inventory mismatch".into());
        }
        for (index, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                l::StatementKind::Call(call) => {
                    if let Some(constructor) = self.declarations.get(&id(&call.call))
                        && constructor_candidate(&constructor.item_meta)
                    {
                        let (holder, targets) = self.check_pair(
                            call,
                            constructor,
                            &block.statements,
                            originals,
                            index,
                        )?;
                        // Charon may duplicate a terminal failure block on both
                        // arms of a short-circuit condition. Every copy must
                        // independently pass the same adjacency and type checks.
                        let entry = plan.0.entry(holder).or_insert(targets);
                        if (entry.text, entry.constructor, entry.panic)
                            != (targets.text, targets.constructor, targets.panic)
                        {
                            return Err("literal panic repeats a formatting temporary".into());
                        }
                        entry.sites += 1;
                    }
                }
                l::StatementKind::Switch(switch) => {
                    let branches = &originals[index]["kind"]["Switch"]["branches"];
                    for (ordinal, branch) in switch.branches.iter().enumerate() {
                        self.walk(branch, &branches[ordinal], plan)?;
                    }
                }
                l::StatementKind::Loop(block) => {
                    self.walk(block, &originals[index]["kind"]["Loop"], plan)?
                }
                _ => {}
            }
        }
        Ok(())
    }
}

impl Plan {
    #[allow(dead_code)] // The legacy executable does not construct shared LLBC witnesses.
    pub(crate) fn build<'s>(
        body: &l::StructuredBody,
        source: &'s l::Source,
        original: &Value,
        declarations: &BTreeMap<l::Id, &'s l::Declaration>,
        records: &RecordContext<'s>,
    ) -> Result<Self> {
        let root = &original["Structured"];
        let witness = Witness {
            original: &root["body"],
            body,
            locals: body
                .locals
                .locals
                .iter()
                .map(|local| (local.index, local))
                .collect(),
            limit: root["bound_body_regions"].as_u64().unwrap_or(0),
            parameters: body.locals.arg_count,
            source,
            declarations,
            records,
        };
        let mut plan = Self::default();
        witness.walk(&body.body, witness.original, &mut plan)?;
        for (&holder, targets) in &plan.0 {
            // Each pair accounts for exactly the definition and the one use
            // of each temporary. No reference may escape a checked pair.
            if local_place_occurrences(witness.original, holder) != 2 * targets.sites
                || local_place_occurrences(witness.original, targets.text) != 2 * targets.sites
            {
                return Err(
                    "literal panic temporaries must each have exactly one checked use".into(),
                );
            }
        }
        Ok(plan)
    }

    pub(crate) fn text_local(&self, local: l::Id) -> bool {
        self.0.values().any(|targets| targets.text == local)
    }

    pub(crate) fn erased_local(&self, local: l::Id) -> bool {
        self.0.contains_key(&local)
    }

    pub(crate) fn constructor(&self, call: &l::CallStatement) -> bool {
        local(&call.dest)
            .and_then(|id| self.0.get(&id))
            .is_some_and(|site| site.constructor == id(&call.call))
    }

    pub(crate) fn panic(&self, call: &l::Panic) -> bool {
        move_place(&call.call)
            .and_then(local)
            .and_then(|id| self.0.get(&id))
            .is_some_and(|site| site.panic == id(&call.call))
    }
}
