//! Closed schema predicates for caller-owned public record data.
use crate::{Binary, BuildError, Expr, ModuleBuilder, SchemaField, Stmt, Symbol, Typeof};
use std::collections::BTreeSet;

/// The admitted field forms in a structural record guard.
#[derive(Debug, Clone)]
pub enum SchemaType {
    Bool,
    U8,
    U32,
    I32,
    F64,
    LiveU32(LiveU32Schema),
    LiveI32(LiveI32Schema),
    Record(RecordSchema),
    Optional(OptionSchema),
    Enum(EnumSchema),
    Vector(VectorSchema),
    Text(TextSchema),
}

/// Check each u32 observation without coercing a changed getter.
#[derive(Debug, Clone)]
pub struct LiveU32Schema(Symbol);

/// Four independent observations, each checked including the sign of zero.
#[derive(Debug, Clone)]
pub struct LiveI32Schema(Symbol);

/// A nullable value wrapper with a module-owned `value` label.
#[derive(Debug, Clone)]
pub struct OptionSchema {
    value: SchemaField,
    element: Box<SchemaType>,
}

/// A validated, ordered, nonempty set of u32 tags.
#[derive(Debug, Clone)]
pub struct EnumSchema(Vec<u32>);

/// An owned binding for the controlled vector guard.
#[derive(Debug, Clone)]
pub struct VectorSchema(Symbol);

/// An owned binding for the well-formed text guard.
#[derive(Debug, Clone)]
pub struct TextSchema(Symbol);

impl SchemaType {
    /// Admit null or an object wrapper with an own `value` field.
    pub fn optional(module: &ModuleBuilder, element: Self) -> Self {
        Self::Optional(OptionSchema {
            value: module.admit_schema_field("value"),
            element: Box::new(element),
        })
    }

    /// Admit only the supplied u32 tags, evaluated in the declared order.
    pub fn enumeration(tags: Vec<u32>) -> Result<Self, BuildError> {
        if tags.is_empty() {
            return Err(BuildError::EmptyEnumTags);
        }
        let mut seen = BTreeSet::new();
        for &tag in &tags {
            if !seen.insert(tag) {
                return Err(BuildError::DuplicateEnumTag(tag));
            }
        }
        Ok(Self::Enum(EnumSchema(tags)))
    }

    /// Keep the original three reads on valid inputs. Checking only one
    /// half of the range per read lets alternating invalid integers pass.
    pub fn live_u32(module: &mut ModuleBuilder) -> Result<(Self, Stmt), BuildError> {
        let function = module.symbol("guard_bound")?;
        let value = module.symbol("number")?;
        let guard = Stmt::function(
            &function,
            vec![value.clone()],
            vec![Stmt::return_(conjunction(vec![
                Expr::is_integer(Expr::local(&value)),
                Expr::binary(Binary::GreaterEqual, Expr::local(&value), number(0)),
                Expr::binary(Binary::LessEqual, Expr::local(&value), number(u32::MAX)),
            ]))],
        );
        Ok((Self::LiveU32(LiveU32Schema(function)), guard))
    }

    /// A changing getter must not combine partial tests on different
    /// invalid integers. Evaluate the usual i32 predicate on each capture.
    pub fn live_i32(module: &mut ModuleBuilder) -> Result<(Self, Stmt), BuildError> {
        let function = module.symbol("guard_signed")?;
        let value = module.symbol("number")?;
        let guard = Stmt::function(
            &function,
            vec![value.clone()],
            vec![Stmt::return_(Self::I32.predicate(&value))],
        );
        Ok((Self::LiveI32(LiveI32Schema(function)), guard))
    }

    /// Construct a unary helper for a native JS array whose items satisfy the
    /// schema. Include the helper before its use, after any element helpers.
    pub fn vector(module: &mut ModuleBuilder, element: &Self) -> Result<(Self, Stmt), BuildError> {
        Self::vector_with_length(module, element, &crate::ArrayLength::default())
    }

    /// Preserve every loop test while validating a proxy's length result
    /// before numeric comparison when the caller requires checked data.
    pub fn vector_with_length(
        module: &mut ModuleBuilder,
        element: &Self,
        length: &crate::ArrayLength,
    ) -> Result<(Self, Stmt), BuildError> {
        let function = module.symbol("guard_vector")?;
        let value = module.symbol("vector")?;
        let index = module.numeric_index("index")?;
        let item = module.symbol("item")?;
        let guard = Stmt::function(
            &function,
            vec![value.clone()],
            vec![
                reject_unless(Expr::is_array(Expr::local(&value))),
                length.each(
                    &value,
                    &index,
                    vec![
                        Stmt::constant(&item, Expr::indexed_read(&value, &index)),
                        reject_unless(element.predicate(&item)),
                    ],
                ),
                Stmt::return_(Expr::boolean(true)),
            ],
        );
        Ok((Self::Vector(VectorSchema(function)), guard))
    }

    /// Construct a unary UTF-16 text-admission helper. Include it before use.
    pub fn text(module: &mut ModuleBuilder) -> Result<(Self, Stmt), BuildError> {
        let function = module.symbol("guard_text")?;
        let value = module.symbol("text")?;
        let guard = Stmt::function(
            &function,
            vec![value.clone()],
            vec![Stmt::return_(Expr::well_formed_text(&value))],
        );
        Ok((Self::Text(TextSchema(function)), guard))
    }

    /// Check an already captured root without wrapping or rereading its parent.
    pub fn predicate(&self, root: &Symbol) -> Expr {
        let mut checks = Vec::new();
        self.append_checks(root, &mut Vec::new(), &mut checks);
        conjunction(checks)
    }

    fn append_checks(&self, root: &Symbol, path: &mut Vec<SchemaField>, checks: &mut Vec<Expr>) {
        let read = || Expr::schema_path_read(root, path);
        match self {
            Self::Bool => checks.push(Expr::typeof_is(read(), Typeof::Boolean)),
            // The vector guard and the checked read bind the element once.
            // Preserve IEEE Number values verbatim, including NaN and -0.
            Self::F64 => checks.push(Expr::typeof_is(read(), Typeof::Number)),
            Self::I32 => checks.extend([
                Expr::is_integer(read()),
                Expr::binary(Binary::GreaterEqual, read(), Expr::i32(i32::MIN)),
                Expr::binary(Binary::LessEqual, read(), Expr::i32(i32::MAX)),
                Expr::logical_not(Expr::is_negative_zero(read())),
            ]),
            Self::U8 | Self::U32 => checks.extend([
                Expr::is_integer(read()),
                Expr::binary(Binary::GreaterEqual, read(), number(0)),
                Expr::binary(
                    Binary::LessEqual,
                    read(),
                    number(if matches!(self, Self::U8) {
                        u8::MAX.into()
                    } else {
                        u32::MAX
                    }),
                ),
            ]),
            Self::LiveU32(LiveU32Schema(helper)) => {
                checks.extend((0..3).map(|_| Expr::call(Expr::local(helper), vec![read()])));
            }
            Self::LiveI32(LiveI32Schema(helper)) => {
                checks.extend((0..4).map(|_| Expr::call(Expr::local(helper), vec![read()])));
            }
            Self::Record(record) => record.append_checks(root, path, checks),
            Self::Optional(option) => {
                let none = Expr::binary(Binary::Equal, read(), Expr::null());
                let mut some = vec![
                    Expr::typeof_is(read(), Typeof::Object),
                    Expr::logical_not(Expr::is_array(read())),
                    Expr::schema_path_has_own(root, path, &option.value),
                ];
                path.push(option.value.clone());
                option.element.append_checks(root, path, &mut some);
                path.pop();
                checks.push(Expr::logical_or(none, conjunction(some)));
            }
            Self::Enum(tags) => checks.push(
                tags.0
                    .iter()
                    .map(|&tag| Expr::binary(Binary::Equal, read(), number(tag)))
                    .reduce(Expr::logical_or)
                    .expect("enum tags are nonempty"),
            ),
            Self::Vector(VectorSchema(helper)) | Self::Text(TextSchema(helper)) => {
                checks.push(Expr::call(Expr::local(helper), vec![read()]));
            }
        }
    }
}

/// An ordered structural record schema. Each field uses a module-owned label.
#[derive(Debug, Clone)]
pub struct RecordSchema {
    fields: Vec<(SchemaField, SchemaType)>,
}

impl RecordSchema {
    /// Field order determines the order of the resulting observations.
    pub fn new(fields: Vec<(SchemaField, SchemaType)>) -> Result<Self, BuildError> {
        let mut names = BTreeSet::new();
        for (field, _) in &fields {
            if !names.insert(field.label()) {
                return Err(BuildError::DuplicateProperty(field.label().to_owned()));
            }
        }
        Ok(Self { fields })
    }

    /// A short-circuit predicate over the original object and its ordinary
    /// property reads. Each check rereads its path in the declared order.
    /// Calls to a text or vector helper read the argument path once.
    pub fn predicate(&self, root: &Symbol) -> Expr {
        self.predicate_at(root, &[])
    }

    /// Preserve a fresh read of every path component on every check.
    pub fn predicate_at(&self, root: &Symbol, path: &[SchemaField]) -> Expr {
        let mut checks = Vec::new();
        self.append_checks(root, &mut path.to_vec(), &mut checks);
        conjunction(checks)
    }

    fn append_checks(&self, root: &Symbol, path: &mut Vec<SchemaField>, checks: &mut Vec<Expr>) {
        let read = || Expr::schema_path_read(root, path);
        checks.extend([
            Expr::binary(Binary::NotEqual, read(), Expr::null()),
            Expr::typeof_is(read(), Typeof::Object),
            Expr::logical_not(Expr::is_array(read())),
        ]);
        for (field, ty) in &self.fields {
            checks.push(Expr::schema_path_has_own(root, path, field));
            path.push(field.clone());
            ty.append_checks(root, path, checks);
            path.pop();
        }
    }
}

fn reject_unless(condition: Expr) -> Stmt {
    Stmt::if_else(
        Expr::logical_not(condition),
        vec![Stmt::return_(Expr::boolean(false))],
        vec![],
    )
}

fn conjunction(checks: Vec<Expr>) -> Expr {
    checks
        .into_iter()
        .reduce(Expr::logical_and)
        .expect("every schema checks its shape or value")
}

fn number(value: u32) -> Expr {
    Expr::number(u64::from(value)).expect("u32 is exactly representable")
}
