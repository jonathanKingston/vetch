//! An opt-in boundary for checked optional record schedules. Public rows
//! are named objects. Private kernel arrays never leave the constructor.
use super::*;
use core_ir::record_options::{Checked, Role};
use js_tooling::{RecordSchema, SchemaType};

fn field_type(ty: Type) -> Result<SchemaType, LoweringError> {
    match ty {
        Type::UInt(UInt::U32) => Ok(SchemaType::U32),
        Type::Bool => Ok(SchemaType::Bool),
        _ => Err(LoweringError::UnsupportedSignature),
    }
}

fn project(
    m: &mut ModuleBuilder,
    entry: &Symbol,
    layout: &RecordLayout,
    field: usize,
    absent: &Value,
) -> Result<Stmt, LoweringError> {
    let fields = layout
        .fields
        .iter()
        .map(|f| Ok((m.admit_schema_field(f.name.clone()), field_type(f.ty)?)))
        .collect::<Result<Vec<_>, LoweringError>>()?;
    let schema = SchemaType::optional(m, SchemaType::Record(RecordSchema::new(fields)?));
    let input = m.symbol("option")?;
    let row = m.symbol("payload")?;
    let value = m.symbol("field")?;
    let selected = &layout.fields[field];
    let fallback = match absent {
        Value::Bool(b) => Expr::boolean(*b),
        Value::UInt {
            ty: UInt::U32,
            value,
        } => Expr::number(*value)?,
        _ => return Err(LoweringError::UnsupportedSignature),
    };
    // Fuse the checked match and return. Re-read .value after the entire
    // validation prefix, then project just the one field the arm consumes.
    let body = vec![
        Stmt::check_rust_value(schema.predicate(&input)),
        Stmt::if_else(Expr::is_null(&input), vec![Stmt::return_(fallback)], vec![]),
        Stmt::constant(
            &row,
            Expr::schema_field_read(&input, &m.admit_schema_field("value")),
        ),
        Stmt::constant(
            &value,
            Expr::schema_field_read(&row, &m.admit_schema_field(selected.name.clone())),
        ),
        Stmt::check_rust_value(field_type(selected.ty)?.predicate(&value)),
        Stmt::return_(Expr::local(&value)),
    ];
    Ok(Stmt::function(entry, vec![input], body))
}

fn construct(
    m: &mut ModuleBuilder,
    entry: &Symbol,
    layout: &RecordLayout,
    types: &[Type],
    kernel: &Symbol,
) -> Result<Stmt, LoweringError> {
    let mut params = Vec::new();
    let mut body = Vec::new();
    for ty in types {
        let p = m.symbol("argument")?;
        body.push(match ty {
            Type::UInt(UInt::U32) => Stmt::check_u32(&p),
            Type::Bool => Stmt::check_bool(&p),
            _ => return Err(LoweringError::UnsupportedSignature),
        });
        params.push(p);
    }
    let row = m.symbol("record")?;
    body.push(Stmt::constant(
        &row,
        Expr::call(
            Expr::local(kernel),
            params.iter().map(Expr::local).collect(),
        ),
    ));
    body.push(Stmt::if_else(
        Expr::binary(Binary::Equal, Expr::local(&row), Expr::unit()),
        vec![Stmt::return_(Expr::null())],
        vec![],
    ));
    let fields = layout
        .fields
        .iter()
        .enumerate()
        .map(|(i, f)| Ok((f.name.clone(), Expr::record_field(Expr::local(&row), i)?)))
        .collect::<Result<Vec<_>, BuildError>>()?;
    body.push(Stmt::return_(Expr::object(vec![(
        "value".into(),
        Expr::object(fields)?,
    )])?));
    Ok(Stmt::function(entry, params, body))
}

pub fn lower(checked: &Checked<'_>) -> Result<GeneratedModule, LoweringError> {
    section(ModuleBuilder::new(), checked)?.finish()
}

pub(crate) fn section(
    mut m: ModuleBuilder,
    checked: &Checked<'_>,
) -> Result<Section, LoweringError> {
    let unit = checked.unit();
    let mut decls = vec![];
    let mut exports = vec![];
    for export in unit.exports() {
        let index = export.function.0;
        let entry = m.symbol("entry")?;
        let wrapper = match &checked.roles()[index] {
            Role::Project {
                record,
                field,
                absent,
            } => project(&mut m, &entry, &unit.records()[record.0], *field, absent)?,
            Role::Construct(record) => {
                let function = &unit.functions()[index];
                let kernel = scalar_into(
                    &mut m,
                    function,
                    &mut decls,
                    None,
                    ScalarTables {
                        static_bytes: &Default::default(),
                        decimal_parser: None,
                        records: unit.records(),
                        enums: &[],
                        record_objects: &[],
                        copies: None,
                        complete_unit: true,
                        byte_reads: ByteReads::ReuseGuard,
                        live_checks: &[],
                        host_symbols: &host_imports::Targets {
                            entries: BTreeMap::new(),
                            wire: false,
                            external: false,
                            lengths: Default::default(),
                        },
                    },
                )?;
                construct(
                    &mut m,
                    &entry,
                    &unit.records()[record.0],
                    &function.ir().parameters,
                    &kernel,
                )?
            }
        };
        decls.push(wrapper);
        exports.push((export.name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: decls,
        exports,
    })
}
