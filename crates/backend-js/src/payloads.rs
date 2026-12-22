//! Explicit host-free ABI for immutable nominal sums. This is a separate
//! entry from lower_unit: an ordinary Option-valued record is never inferred
//! to be an enum. Kernel code is emitted by the shared Core backend.
use super::*;
use core_ir::{CompilationUnit, RecordId};
use js_tooling::Typeof;

pub mod live;
pub mod result_inputs;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sum {
    Tagged,
    Result,
}

type Result<T> = std::result::Result<T, LoweringError>;
const REFUSE: LoweringError = LoweringError::UnsupportedSignature;

struct Codecs<'a> {
    products: bool,
    unit: &'a CompilationUnit,
    sums: &'a BTreeMap<RecordId, Sum>,
    inputs: Vec<Symbol>,
    outputs: Vec<Symbol>,
}

fn equal(x: Expr, y: Expr) -> Expr {
    Expr::binary(Binary::Equal, x, y)
}
fn check(expr: Expr) -> Stmt {
    Stmt::check_rust_value(expr)
}
fn read(m: &mut ModuleBuilder, v: &Symbol, key: &str, body: &mut Vec<Stmt>) -> Result<Symbol> {
    let key = m.admit_schema_field(key);
    body.push(check(Expr::schema_path_has_own(v, &[], &key)));
    let data = m.symbol("field")?;
    body.push(Stmt::constant(&data, Expr::schema_field_read(v, &key)));
    Ok(data)
}
fn exact_size(m: &mut ModuleBuilder, v: &Symbol, n: usize, body: &mut Vec<Stmt>) -> Result<()> {
    let keys = m.symbol("keys")?;
    body.push(Stmt::constant(&keys, Expr::own_enumerable_keys(v)));
    let length = m.admit_schema_field("length");
    body.push(check(equal(
        Expr::schema_field_read(&keys, &length),
        Expr::number(n as u64)?,
    )));
    Ok(())
}

impl Codecs<'_> {
    fn input(
        &self,
        m: &mut ModuleBuilder,
        body: &mut Vec<Stmt>,
        ty: Type,
        v: &Symbol,
        top: bool,
    ) -> Result<Expr> {
        let x = Expr::local(v);
        match ty {
            Type::UInt(UInt::U32) if top => body.push(Stmt::check_u32(v)),
            Type::UInt(UInt::U32) => body.push(check(Expr::logical_and(
                Expr::logical_and(
                    Expr::is_integer(x.clone()),
                    Expr::binary(Binary::LessEqual, Expr::number(0)?, x.clone()),
                ),
                Expr::binary(Binary::LessEqual, x.clone(), Expr::number(u32::MAX.into())?),
            ))),
            Type::I32 if self.products && top => body.push(Stmt::check_i32(v)),
            Type::F64 if self.products && top => body.push(Stmt::check_f64(v)),
            Type::I32 if self.products => {
                body.push(check(js_tooling::SchemaType::I32.predicate(v)))
            }
            Type::F64 if self.products => {
                body.push(check(js_tooling::SchemaType::F64.predicate(v)))
            }
            Type::Bool if top => body.push(Stmt::check_bool(v)),
            // A malformed field invalidates its enclosing payload. Check
            // the captured local, never the getter again.
            Type::Bool => body.push(check(Expr::typeof_is(x.clone(), Typeof::Boolean))),
            Type::Record(id) => {
                if self.sums.get(&id) == Some(&Sum::Result) {
                    return Err(REFUSE);
                }
                let data = m.symbol("owned")?;
                body.push(Stmt::constant(
                    &data,
                    Expr::call(Expr::local(&self.inputs[id.0]), vec![x]),
                ));
                return Ok(Expr::local(&data));
            }
            _ => return Err(REFUSE),
        }
        Ok(x)
    }

    fn fields(
        &self,
        m: &mut ModuleBuilder,
        body: &mut Vec<Stmt>,
        v: &Symbol,
        id: RecordId,
        tagged: bool,
    ) -> Result<Expr> {
        if self.sums.contains_key(&id) {
            return Err(REFUSE);
        }
        let mut values = vec![];
        for f in &self.unit.records()[id.0].fields {
            let field = read(m, v, &f.name, body)?;
            values.push(self.input(m, body, f.ty, &field, false)?);
        }
        exact_size(m, v, values.len() + usize::from(tagged), body)?;
        Ok(Expr::record(values))
    }

    fn decode(&self, m: &mut ModuleBuilder, id: RecordId) -> Result<Stmt> {
        let v = m.symbol("input")?;
        let mut body = vec![check(Expr::logical_and(
            Expr::logical_and(
                Expr::typeof_is(Expr::local(&v), Typeof::Object),
                Expr::logical_not(Expr::is_null(&v)),
            ),
            Expr::logical_not(Expr::is_array(Expr::local(&v))),
        ))];
        match self.sums.get(&id) {
            Some(Sum::Tagged) => {
                let tag = read(m, &v, "$tag", &mut body)?;
                let slots = &self.unit.records()[id.0].fields;
                for (k, slot) in slots.iter().enumerate() {
                    let Type::Option(OptionPayload::Record(payload)) = slot.ty else {
                        return Err(REFUSE);
                    };
                    let mut branch = vec![];
                    let value = self.fields(m, &mut branch, &v, payload, true)?;
                    let mut private = vec![Expr::null(); slots.len()];
                    private[k] = Expr::object(vec![("value".into(), value)])?;
                    branch.push(Stmt::return_(Expr::record(private)));
                    body.push(Stmt::if_else(
                        equal(Expr::local(&tag), Expr::string(&slot.name)),
                        branch,
                        vec![],
                    ));
                }
                body.push(check(Expr::boolean(false)));
            }
            Some(Sum::Result) => return Err(REFUSE),
            None => {
                let fields = self.fields(m, &mut body, &v, id, false)?;
                body.push(Stmt::return_(fields));
            }
        }
        Ok(Stmt::function(&self.inputs[id.0], vec![v], body))
    }

    fn output(&self, ty: Type, value: Expr) -> Result<Expr> {
        match ty {
            Type::Record(id) => Ok(Expr::call(Expr::local(&self.outputs[id.0]), vec![value])),
            Type::UInt(UInt::U32) | Type::Bool => Ok(value),
            Type::I32 | Type::F64 if self.products => Ok(value),
            _ => Err(REFUSE),
        }
    }
    fn object(&self, id: RecordId, v: Expr, tag: Option<&str>) -> Result<Expr> {
        if self.sums.contains_key(&id) {
            return Err(REFUSE);
        }
        let mut fields = vec![];
        if let Some(tag) = tag {
            fields.push(("$tag".into(), Expr::string(tag)));
        }
        for (i, f) in self.unit.records()[id.0].fields.iter().enumerate() {
            fields.push((
                f.name.clone(),
                self.output(f.ty, Expr::record_field(v.clone(), i)?)?,
            ));
        }
        Ok(Expr::object(fields)?)
    }

    fn encode(&self, m: &mut ModuleBuilder, id: RecordId) -> Result<Stmt> {
        let v = m.symbol("privateValue")?;
        let mut body = vec![];
        if let Some(sum) = self.sums.get(&id) {
            let field = m.admit_schema_field("value");
            for (i, f) in self.unit.records()[id.0].fields.iter().enumerate() {
                let slot = m.symbol("slot")?;
                body.push(Stmt::constant(
                    &slot,
                    Expr::record_field(Expr::local(&v), i)?,
                ));
                let value = Expr::schema_field_read(&slot, &field);
                let object = match (sum, f.ty) {
                    // Some(()) is a present slot. Keep the own key even
                    // though its value is JavaScript undefined.
                    (Sum::Result, Type::Option(OptionPayload::Unit)) => {
                        Expr::object(vec![(f.name.clone(), value)])?
                    }
                    (Sum::Result, Type::Option(OptionPayload::String))
                        if self.unit.boundary() == core_ir::Boundary::CheckedRustStrings =>
                    {
                        Expr::object(vec![(f.name.clone(), value)])?
                    }
                    (Sum::Result, Type::Option(payload)) => {
                        Expr::object(vec![(f.name.clone(), self.output(payload.ty(), value)?)])?
                    }
                    (Sum::Tagged, Type::Option(OptionPayload::Record(payload))) => {
                        self.object(payload, value, Some(&f.name))?
                    }
                    _ => return Err(REFUSE),
                };
                body.push(Stmt::if_else(
                    Expr::logical_not(Expr::is_null(&slot)),
                    vec![Stmt::return_(object)],
                    vec![],
                ));
            }
            body.push(check(Expr::boolean(false)));
        } else {
            body.push(Stmt::return_(self.object(id, Expr::local(&v), None)?));
        }
        Ok(Stmt::function(&self.outputs[id.0], vec![v], body))
    }
}

/// Only use with the explicit layouts produced by checked source admission.
pub fn lower(unit: &CompilationUnit, sums: &BTreeMap<RecordId, Sum>) -> Result<GeneratedModule> {
    lower_with_views(unit, sums, None, false)
}

/// A separate opt-in call. Export names and result codecs stay unchanged.
pub fn lower_live(
    unit: &CompilationUnit,
    sums: &BTreeMap<RecordId, Sum>,
    views: live::Views<'_>,
) -> Result<GeneratedModule> {
    lower_with_views(unit, sums, Some(views), false)
}

/// The source checker supplies only nominal product layouts in this mode.
/// Do not reinterpret tagged payloads, Results or tuple codecs as records.
pub fn lower_live_products(
    unit: &CompilationUnit,
    views: live::Views<'_>,
) -> Result<GeneratedModule> {
    if views.roots.is_empty() && views.transfers.is_empty() {
        return Err(REFUSE);
    }
    lower_with_views(unit, &BTreeMap::new(), Some(views), true)
}

fn lower_with_views(
    unit: &CompilationUnit,
    sums: &BTreeMap<RecordId, Sum>,
    views: Option<live::Views<'_>>,
    products: bool,
) -> Result<GeneratedModule> {
    section(ModuleBuilder::new(), unit, sums, views, products)?.finish()
}

pub(super) fn section(
    mut m: ModuleBuilder,
    unit: &CompilationUnit,
    sums: &BTreeMap<RecordId, Sum>,
    views: Option<live::Views<'_>>,
    products: bool,
) -> Result<Section> {
    if unit.boundary() != core_ir::Boundary::CheckedRustScalars
        || unit.external_abi().is_some()
        || (views.is_none() && !unit.host_capabilities().is_empty())
        || sums.keys().any(|id| id.0 >= unit.records().len())
    {
        return Err(REFUSE);
    }
    let mut decls = vec![];
    let mut symbols = |count: usize, name: &str| {
        (0..count)
            .map(|_| m.symbol(name))
            .collect::<std::result::Result<Vec<_>, _>>()
    };
    let codecs = Codecs {
        products,
        unit,
        sums,
        inputs: symbols(unit.records().len(), "decode")?,
        outputs: symbols(unit.records().len(), "encode")?,
    };
    let entries = symbols(unit.functions().len(), "kernel")?;
    let product_word = if products {
        let (word, guard) = js_tooling::SchemaType::live_u32(&mut m)?;
        decls.push(guard);
        Some(word)
    } else {
        None
    };
    for i in 0..unit.records().len() {
        if sums.get(&RecordId(i)) != Some(&Sum::Result) {
            decls.push(if let Some(word) = &product_word {
                codecs.guard_product(&mut m, RecordId(i), word)?
            } else if views.as_ref().is_some_and(|v| !v.roots.is_empty()) {
                codecs.guard_view(&mut m, RecordId(i))?
            } else {
                codecs.decode(&mut m, RecordId(i))?
            });
        }
        decls.push(codecs.encode(&mut m, RecordId(i))?);
    }
    let mut hosts = host_imports::Targets {
        entries: BTreeMap::new(),
        wire: false,
        external: false,
        lengths: Default::default(),
    };
    if let Some(views) = &views {
        codecs.bind_views(views, &mut m, &mut decls, &mut hosts, products)?;
    }
    let tables = ScalarTables {
        static_bytes: &Default::default(),
        decimal_parser: None,
        records: unit.records(),
        enums: unit.enums(),
        host_symbols: &hosts,
        record_objects: &[],
        copies: None,
        complete_unit: true,
        byte_reads: super::ByteReads::ReuseGuard,
        live_checks: &[],
    };
    let reachable = views
        .as_ref()
        .filter(|v| !v.roots.is_empty())
        .map(|v| v.reachable(unit));
    for (i, f) in unit.functions().iter().enumerate() {
        let start = decls.len();
        scalar_into(
            &mut m,
            f,
            &mut decls,
            Some(FunctionLinks {
                inline_forward: false,
                entries: &entries,
                entry: &entries[i],
            }),
            tables,
        )?;
        // Keep backend admission for every function before omitting the
        // disconnected owned implementation from the emitted group.
        if reachable.as_ref().is_some_and(|ids| !ids.contains(&i)) {
            decls.truncate(start);
        }
    }
    let mut exports = vec![];
    for export in unit.exports() {
        let entry = m.symbol("entry")?;
        let ir = unit.functions()[export.function.0].ir();
        let mut body = vec![];
        let mut args = vec![];
        let mut params = vec![];
        for &ty in &ir.parameters {
            let p = m.symbol("argument")?;
            args.push(codecs.input(&mut m, &mut body, ty, &p, true)?);
            params.push(p);
        }
        let target = views
            .as_ref()
            .and_then(|v| v.roots.get(&export.function.0))
            .copied()
            .unwrap_or(export.function);
        let value = Expr::call(Expr::local(&entries[target.0]), args);
        // An authenticated by-value move returns its guarded argument.
        // Encoding that result would enumerate its fields a second time
        // and replace the original object (including its prototype).
        let transfer = views
            .as_ref()
            .is_some_and(|v| v.transfers.contains(&export.function.0));
        body.push(Stmt::return_(if transfer {
            value
        } else {
            codecs.output(ir.result, value)?
        }));
        decls.push(Stmt::function(&entry, params, body));
        exports.push((export.name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    })
}
