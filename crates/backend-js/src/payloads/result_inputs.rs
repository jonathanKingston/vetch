//! A live public Result is a JS object, never a raw exported Core Result.
//! Capture one receiver, run its structural guard, then let the checked
//! scalar kernel choose the arm and request each fresh field observation.
use super::*;
use core_ir::{
    ResultArm,
    result_inputs::{Entry, Observation},
};
use js_tooling::SchemaType;

fn schema(ty: Type) -> Result<SchemaType> {
    match ty {
        Type::Bool => Ok(SchemaType::Bool),
        Type::I32 => Ok(SchemaType::I32),
        Type::F64 => Ok(SchemaType::F64),
        Type::UInt(UInt::U32) => Ok(SchemaType::U32),
        _ => Err(REFUSE),
    }
}
fn field(arm: ResultArm) -> &'static str {
    match arm {
        ResultArm::Ok => "ok",
        ResultArm::Err => "err",
    }
}

fn observe(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    root: &Entry,
    arm: ResultArm,
    body: &mut Vec<Stmt>,
) -> Result<Expr> {
    let key = m.admit_schema_field(field(arm));
    let value = m.symbol("observed")?;
    body.push(Stmt::constant(
        &value,
        Expr::schema_field_read(receiver, &key),
    ));
    let ty = root.layout().payload(arm);
    body.push(check(if ty == Type::Unit {
        equal(Expr::local(&value), Expr::unit())
    } else if ty == Type::String {
        Expr::well_formed_text(&value)
    } else {
        schema(ty)?.predicate(&value)
    }));
    Ok(Expr::local(&value))
}

fn guard_arm(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    root: &Entry,
    arm: ResultArm,
) -> Result<Vec<Stmt>> {
    let mut body = vec![];
    if arm == ResultArm::Err {
        let key = m.admit_schema_field(field(arm));
        body.push(check(Expr::schema_path_has_own(receiver, &[], &key)));
    }
    if let Some(layout) = root.record(arm) {
        // Emit at most one helper per integer kind in this arm.
        let mut word = None;
        let mut signed = None;
        for field in &layout.fields {
            let (slot, (ty, guard)) = match field.ty {
                Type::UInt(UInt::U32) if word.is_none() => (&mut word, SchemaType::live_u32(m)?),
                Type::I32 if signed.is_none() => (&mut signed, SchemaType::live_i32(m)?),
                _ => continue,
            };
            body.push(guard);
            *slot = Some(ty);
        }
        let fields = layout
            .fields
            .iter()
            .map(|f| {
                let ty = match f.ty {
                    Type::UInt(UInt::U32) => word.clone().ok_or(REFUSE)?,
                    Type::I32 => signed.clone().ok_or(REFUSE)?,
                    other => schema(other)?,
                };
                Ok((m.admit_schema_field(&f.name), ty))
            })
            .collect::<Result<Vec<_>>>()?;
        let schema = js_tooling::RecordSchema::new(fields)?;
        let path = [m.admit_schema_field(field(arm))];
        body.push(check(schema.predicate_at(receiver, &path)));
        return Ok(body);
    }
    let times = match root.layout().payload(arm) {
        Type::Bool | Type::Unit | Type::String | Type::F64 => 1,
        Type::UInt(UInt::U32) => 3,
        // Integer, lower bound, upper bound and the signed-zero test.
        Type::I32 => 4,
        _ => return Err(REFUSE),
    };
    for _ in 0..times {
        observe(m, receiver, root, arm, &mut body)?;
    }
    Ok(body)
}

// The live entry owns one checked unit. Keep its kernel, match and
// wrapper in the invocation scope so receiver observations cannot leak.
fn packed_call(
    m: &mut ModuleBuilder,
    unit: &CompilationUnit,
    body: &mut Vec<Stmt>,
    targets: &host_imports::Targets,
    arguments: Vec<Expr>,
    live_checks: &[(OptionPayload, Symbol)],
) -> Result<Expr> {
    let [export] = unit.exports() else {
        return Err(REFUSE);
    };
    let id = RecordId(0);
    if unit.records().len() != 1
        || unit.functions()[export.function.0].ir().result != Type::Record(id)
    {
        return Err(REFUSE);
    }
    let out = m.symbol("encode")?;
    let sums = BTreeMap::from([(id, Sum::Result)]);
    let codecs = Codecs {
        products: false,
        unit,
        sums: &sums,
        inputs: vec![],
        outputs: vec![out.clone()],
    };
    body.push(codecs.encode(m, id)?);
    let entries = unit
        .functions()
        .iter()
        .map(|_| m.symbol("kernel"))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let tables = ScalarTables {
        static_bytes: &Default::default(),
        decimal_parser: None,
        records: unit.records(),
        enums: unit.enums(),
        host_symbols: targets,
        record_objects: &[],
        copies: None,
        complete_unit: true,
        byte_reads: ByteReads::ReuseGuard,
        live_checks,
    };
    for (i, f) in unit.functions().iter().enumerate() {
        scalar_into(
            m,
            f,
            body,
            Some(FunctionLinks {
                inline_forward: false,
                entries: &entries,
                entry: &entries[i],
            }),
            tables,
        )?;
    }
    let packed = Expr::call(Expr::local(&entries[export.function.0]), arguments);
    Ok(Expr::call(Expr::local(&out), vec![packed]))
}

pub fn lower(roots: &[Entry]) -> Result<GeneratedModule> {
    section(ModuleBuilder::new(), roots)?.finish()
}

pub(crate) fn section(mut m: ModuleBuilder, roots: &[Entry]) -> Result<Section> {
    let profile = roots.first().ok_or(REFUSE)?.core().profile();
    let mut decls = vec![];
    let mut exports = vec![];
    let ok = m.admit_schema_field("ok");
    for root in roots {
        let unit = root.core();
        if unit.profile() != profile {
            return Err(REFUSE);
        }
        let entry = m.symbol("entry")?;
        let receiver = m.symbol("result")?;
        let tag = || Expr::schema_path_has_own(&receiver, &[], &ok);
        let mut body = vec![live::object(&receiver)];
        exact_size(&mut m, &receiver, 1, &mut body)?;
        body.push(Stmt::if_else(
            tag(),
            guard_arm(&mut m, &receiver, root, ResultArm::Ok)?,
            guard_arm(&mut m, &receiver, root, ResultArm::Err)?,
        ));
        // The public guard precedes scalar checks. A throwing receiver
        // getter wins over a malformed later argument, before dispatch.
        let mut parameters = vec![receiver.clone()];
        let mut arguments = vec![];
        for ty in &unit.functions()[0].ir().parameters {
            let value = m.symbol("argument")?;
            body.push(match ty {
                Type::Bool => Stmt::check_bool(&value),
                Type::I32 => Stmt::check_i32(&value),
                Type::F64 => Stmt::check_f64(&value),
                Type::UInt(UInt::U32) => Stmt::check_u32(&value),
                _ => return Err(REFUSE),
            });
            arguments.push(Expr::local(&value));
            parameters.push(value);
        }
        let mut targets = host_imports::Targets {
            entries: BTreeMap::new(),
            wire: false,
            external: false,
            lengths: Default::default(),
        };
        for (i, &effect) in root.effects().iter().enumerate() {
            let op = m.symbol("observe")?;
            let mut steps = vec![];
            let value = match effect {
                Observation::IsOk => tag(),
                Observation::RecordField(arm, index) => {
                    let member = root
                        .record(arm)
                        .and_then(|r| r.fields.get(index))
                        .ok_or(REFUSE)?;
                    let record = m.symbol("payload")?;
                    let leaf = m.symbol("leaf")?;
                    steps.push(Stmt::constant(
                        &record,
                        Expr::schema_field_read(&receiver, &m.admit_schema_field(field(arm))),
                    ));
                    steps.push(Stmt::constant(
                        &leaf,
                        Expr::schema_field_read(&record, &m.admit_schema_field(&member.name)),
                    ));
                    steps.push(check(schema(member.ty)?.predicate(&leaf)));
                    Expr::local(&leaf)
                }
                Observation::Field(arm) => observe(&mut m, &receiver, root, arm, &mut steps)?,
            };
            steps.push(Stmt::return_(value));
            body.push(Stmt::function(&op, vec![], steps));
            targets
                .entries
                .insert(i, host_imports::Target::LivePayload(op));
        }
        let result = if matches!(root.owned().ir().result, Type::Result(_)) {
            packed_call(&mut m, unit, &mut body, &targets, arguments, &[])?
        } else {
            let kernel = scoped_kernel(&mut m, &unit.functions()[0], &mut body, &targets)?;
            Expr::call(Expr::local(&kernel), arguments)
        };
        body.push(Stmt::return_(result));
        decls.push(Stmt::function(&entry, parameters, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    })
}

/// Preserve the checked Option receiver and let only MatchOptionalRecord
/// read its value. The output is a fresh public Result object.
pub fn lower_option_results(
    roots: &[core_ir::result_packing::OptionEntry],
) -> Result<GeneratedModule> {
    let mut m = ModuleBuilder::new();
    let profile = roots.first().ok_or(REFUSE)?.core().profile();
    let mut decls = vec![];
    let mut exports = vec![];
    for root in roots {
        let unit = root.core();
        if unit.profile() != profile {
            return Err(REFUSE);
        }
        let entry = m.symbol("entry")?;
        let checks = [option_boundary::packed_check(&mut m, &mut decls, root)?];
        let mut body = vec![];
        let mut parameters = vec![];
        for ty in &unit.functions()[0].ir().parameters {
            let p = m.symbol("argument")?;
            body.push(match ty {
                Type::Option(payload) => {
                    option_boundary::validate_live(&mut m, &p, *payload, &checks)?
                }
                Type::Bool => Stmt::check_bool(&p),
                Type::UInt(UInt::U32) => Stmt::check_u32(&p),
                _ => return Err(REFUSE),
            });
            parameters.push(p);
        }
        let targets = host_imports::Targets {
            entries: BTreeMap::new(),
            wire: false,
            external: false,
            lengths: Default::default(),
        };
        let args = parameters.iter().map(Expr::local).collect();
        let result = packed_call(&mut m, unit, &mut body, &targets, args, &checks)?;
        body.push(Stmt::return_(result));
        decls.push(Stmt::function(&entry, parameters, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    }
    .finish()
}

pub(crate) fn text_section(
    mut m: ModuleBuilder,
    roots: &[core_ir::result_packing::TextEntry],
) -> Result<Section> {
    let profile = roots.first().ok_or(REFUSE)?.core().profile();
    let mut decls = vec![];
    let mut exports = vec![];
    let targets = host_imports::Targets {
        entries: BTreeMap::new(),
        wire: false,
        external: false,
        lengths: Default::default(),
    };
    for root in roots {
        let unit = root.core();
        if unit.profile() != profile {
            return Err(REFUSE);
        }
        let entry = m.symbol("entry")?;
        let mut params = vec![];
        let mut body = vec![];
        let mut args = vec![];
        for ty in &unit.functions()[0].ir().parameters {
            let p = m.symbol(match ty {
                Type::Str | Type::String => "text",
                Type::Bool => "condition",
                Type::UInt(UInt::U32) => "code",
                _ => return Err(REFUSE),
            })?;
            body.push(match ty {
                Type::Str | Type::String => Stmt::check_rust_value(Expr::well_formed_text(&p)),
                Type::Bool => Stmt::check_bool(&p),
                Type::UInt(UInt::U32) => Stmt::check_u32(&p),
                _ => return Err(REFUSE),
            });
            args.push(Expr::local(&p));
            params.push(p);
        }
        let result = packed_call(&mut m, unit, &mut body, &targets, args, &[])?;
        body.push(Stmt::return_(result));
        decls.push(Stmt::function(&entry, params, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    })
}
