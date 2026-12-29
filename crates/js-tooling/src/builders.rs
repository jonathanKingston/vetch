//! Restricted, owned construction language. Oxc types never cross this API.
mod array_length;
mod decimal;
use crate::{ScopeReport, generate_module};
pub use array_length::ArrayLength;
use oxc::{
    allocator::{Allocator, ArenaVec},
    ast::{ast::*, builder::AstBuilder},
    span::{SPAN, SourceType},
    str::Ident,
    syntax::operator::{AssignmentOperator, BinaryOperator, LogicalOperator, UnaryOperator},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

/// An unforgeable module-owned binding handle. Hints do not determine identity.
/// ```compile_fail
/// use js_tooling::Symbol;
/// let forged = Symbol { id: 0 };
/// ```
#[derive(Debug, Clone)]
pub struct Symbol {
    owner: Arc<()>,
    id: usize,
    name: String,
}
impl Symbol {
    /// Hygienic spelling, for diagnostics and checking generated scope reports.
    pub fn generated_name(&self) -> &str {
        &self.name
    }
}

/// An opaque module-owned numeric index binding, usable only after a checked
/// binding or inside the controlled `for_each_index` body.
/// There is no unchecked constructor or public access to its internal Symbol.
/// ```compile_fail
/// use js_tooling::{ModuleBuilder, NumericIndex};
/// let mut module = ModuleBuilder::new();
/// let forged = NumericIndex(module.symbol("unchecked").unwrap());
/// ```
/// ```compile_fail
/// use js_tooling::ModuleBuilder;
/// let mut module = ModuleBuilder::new();
/// let index = module.numeric_index("index").unwrap();
/// let escaped_symbol = index.symbol();
/// ```
#[derive(Debug, Clone)]
pub struct NumericIndex(Symbol);

/// A literal schema label explicitly admitted by this module's caller.
/// This token checks builder ownership, not schema validity or object shape.
/// ```compile_fail
/// use js_tooling::SchemaField;
/// let forged = SchemaField { name: "value".into() };
/// ```
#[derive(Debug, Clone)]
pub struct SchemaField {
    owner: Arc<()>,
    name: String,
}

impl SchemaField {
    pub(crate) fn label(&self) -> &str {
        &self.name
    }
}

pub const MAX_SAFE_INTEGER: u64 = 9_007_199_254_740_991;

#[derive(Debug, Clone, Copy)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
    ShiftRightUnsigned,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// Closed set of JavaScript `typeof` results used by admission predicates.
#[derive(Debug, Clone, Copy)]
pub enum Typeof {
    Boolean,
    Number,
    Object,
    BigInt,
    String,
}

impl Typeof {
    fn spelling(self) -> &'static str {
        match self {
            Self::Boolean => "boolean",
            Self::Number => "number",
            Self::Object => "object",
            Self::BigInt => "bigint",
            Self::String => "string",
        }
    }
}

/// Opaque expression: literals, symbol references, binary operations and calls.
/// There is no source-snippet constructor.
/// ```compile_fail
/// use js_tooling::Expr;
/// let expression = Expr::raw("arbitraryJavaScript()");
/// ```
#[derive(Debug, Clone)]
pub struct Expr(ExprKind);
#[derive(Debug, Clone)]
enum ExprKind {
    NamedFunction(Box<Stmt>),
    Record(Vec<Expr>),
    RecordField(Box<Expr>, u64),
    SchemaPathRead(Symbol, Vec<SchemaField>),
    SchemaPathHasOwn(Symbol, Vec<SchemaField>, SchemaField),
    OwnEnumerableKeys(Symbol),
    IndexedRead(Symbol, Symbol),
    ArrayPushOne(Symbol, Box<Expr>),
    ArrayPop(Symbol),
    NewMap { weak: bool },
    MapMember(Box<Expr>, &'static str),
    ArrayRepeat(Box<[Symbol; 2]>, Box<[Expr; 2]>),
    SpliceOne(Symbol, Symbol),
    IndexValue(NumericIndex),
    ByteSliceLength(Symbol),
    StrAsBytes(Symbol),
    TextIndexOf(Symbol, Symbol),
    TextBefore(Symbol, Symbol),
    TextAfter(Symbol, Symbol, Symbol),
    TextFirstUnit(Symbol),
    TextFirstPoint(Symbol),
    TextScalarSlice(Symbol, bool),
    TextCodeUnit(Symbol, NumericIndex),
    TextLastUnit(Symbol),
    TextStartsWith(Symbol, Symbol),
    TextAfterPrefix(Symbol, Symbol),
    TextEndsWith(Symbol, Symbol),
    TextBeforeSuffix(Symbol, Symbol),
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    FloorDiv(Symbol, Symbol),
    IsInteger(Box<Expr>),
    IsNegativeZero(Box<Expr>),
    IsArray(Box<Expr>),
    Object(Vec<(String, Expr)>),
    Unit,
    Null,
    Number(u64),
    FiniteMagnitude(f64),
    BigInt(u128),
    TypeofIs(Box<Expr>, Typeof),
    WellFormedText(Symbol),
    NumberFromBigInt(Symbol),
    BigIntFromUnsigned(Symbol),
    Bool(bool),
    String(String),
    Local(Symbol),
    Binary(Binary, Box<Expr>, Box<Expr>),
    Logical(LogicalOperator, Box<Expr>, Box<Expr>),
    LogicalNot(Box<Expr>),
    Negate(Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
}
impl Expr {
    /// A regular, constructable callback. The name is local to its body.
    pub fn named_function(symbol: &Symbol, parameters: Vec<Symbol>, body: Vec<Stmt>) -> Self {
        Self(ExprKind::NamedFunction(Box::new(Stmt::function(
            symbol, parameters, body,
        ))))
    }

    /// Dense private record storage. No holes, spreads or arbitrary member access.
    pub fn record(fields: Vec<Self>) -> Self {
        Self(ExprKind::Record(fields))
    }
    /// An exact ordinal access, not a caller-selected property expression.
    pub fn record_field(record: Self, field: usize) -> Result<Self, BuildError> {
        let index = u64::try_from(field).map_err(|_| BuildError::InexactNumber)?;
        Self::number(index)?;
        Ok(Self(ExprKind::RecordField(Box::new(record), index)))
    }
    /// Dynamic numeric access requires an owned, already checked index token.
    /// Target shape and the relationship to its actual length are caller facts.
    /// ```compile_fail
    /// use js_tooling::{Expr, ModuleBuilder};
    /// let mut module = ModuleBuilder::new();
    /// let array = module.symbol("array").unwrap();
    /// let unchecked = module.symbol("key").unwrap();
    /// let read = Expr::indexed_read(&array, &unchecked);
    /// ```
    pub fn indexed_read(array: &Symbol, index: &NumericIndex) -> Self {
        Self(ExprKind::IndexedRead(array.clone(), index.0.clone()))
    }
    /// Use the ordinary splice method and read element zero from its result.
    /// The caller proves the bound on this receiver. Do not repeat the length
    /// observation here, since even a successful read may change the array.
    pub fn array_remove_one(array: &Symbol, index: &NumericIndex) -> Self {
        Self::record_field(Self(ExprKind::SpliceOne(array.clone(), index.0.clone())), 0)
            .expect("exact zero")
    }
    /// Invoke the captured object's ordinary push method with one value.
    /// The method lookup, receiver, mutation and any exception belong to JS.
    pub fn array_push_one(array: &Symbol, value: Self) -> Self {
        Self(ExprKind::ArrayPushOne(array.clone(), Box::new(value)))
    }
    /// Pop once from the same captured array after checking its live length.
    pub fn array_pop(array: &Symbol) -> Self {
        Self(ExprKind::ArrayPop(array.clone()))
    }

    /// Closed collection primitives. Property names are fixed here, never taken
    /// from LLBC or a dynamic string key.
    pub fn new_map() -> Self {
        Self(ExprKind::NewMap { weak: false })
    }
    pub fn new_weak_map() -> Self {
        Self(ExprKind::NewMap { weak: true })
    }
    pub fn map_get(receiver: Self, key: Self) -> Self {
        Self::call(
            Self(ExprKind::MapMember(Box::new(receiver), "get")),
            vec![key],
        )
    }
    pub fn map_has(receiver: Self, key: Self) -> Self {
        Self::call(
            Self(ExprKind::MapMember(Box::new(receiver), "has")),
            vec![key],
        )
    }
    pub fn map_set(receiver: Self, key: Self, value: Self) -> Self {
        Self::call(
            Self(ExprKind::MapMember(Box::new(receiver), "set")),
            vec![key, value],
        )
    }
    pub fn map_size(receiver: Self) -> Self {
        Self(ExprKind::MapMember(Box::new(receiver), "size"))
    }
    /// Evaluate item, then count, once each. The caller supplies a copyable
    /// scalar and a nonnegative integer count in the JS Array length range.
    pub fn array_repeat(
        module: &mut ModuleBuilder,
        value: Expr,
        count: Expr,
    ) -> Result<Self, BuildError> {
        let names = [module.symbol("item")?, module.symbol("count")?];
        Ok(Self(ExprKind::ArrayRepeat(
            Box::new(names),
            Box::new([value, count]),
        )))
    }
    /// Read only the fixed `length` property of a caller-admitted byte view.
    /// View shape, ordinary-property semantics and stability remain caller facts.
    pub fn byte_slice_length(slice: &Symbol) -> Self {
        Self(ExprKind::ByteSliceLength(slice.clone()))
    }
    /// Encode a captured, well-formed Rust string view as UTF-8.
    pub fn str_as_bytes(text: &Symbol) -> Self {
        Self(ExprKind::StrAsBytes(text.clone()))
    }
    /// Position of a literal match, in the captured text's UTF-16 units.
    pub fn text_index_of(text: &Symbol, pattern: &Symbol) -> Self {
        Self(ExprKind::TextIndexOf(text.clone(), pattern.clone()))
    }
    /// Caller proves a successful indexOf on this same text.
    pub fn text_before_match(text: &Symbol, position: &Symbol) -> Self {
        Self(ExprKind::TextBefore(text.clone(), position.clone()))
    }
    /// Caller proves a successful indexOf for this same text and pattern.
    pub fn text_after_match(text: &Symbol, position: &Symbol, pattern: &Symbol) -> Self {
        Self(ExprKind::TextAfter(
            text.clone(),
            position.clone(),
            pattern.clone(),
        ))
    }
    /// One UTF-16 unit from a checked or controlled-loop index.
    pub fn text_code_unit(text: &Symbol, index: &NumericIndex) -> Self {
        Self(ExprKind::TextCodeUnit(text.clone(), index.clone()))
    }
    /// Read the first Unicode scalar from a captured well-formed string.
    /// Empty input has no scalar and returns zero.
    pub fn text_first_point(text: &Symbol) -> Self {
        Self::conditional(
            Self::binary(Binary::Equal, Self::byte_slice_length(text), Self::i32(0)),
            Self::i32(0),
            Self(ExprKind::TextFirstPoint(text.clone())),
        )
    }
    /// Take the first scalar, or skip it when `rest` is true. The cut
    /// position is always computed from the same captured string.
    pub fn text_scalar_slice(text: &Symbol, rest: bool) -> Self {
        Self(ExprKind::TextScalarSlice(text.clone(), rest))
    }
    /// Read the last UTF-16 unit of a nonempty primitive string. The caller
    /// establishes nonemptiness before this expression is evaluated.
    pub fn text_last_unit(text: &Symbol) -> Self {
        Self(ExprKind::TextLastUnit(text.clone()))
    }
    /// Test one literal prefix of a captured, well-formed string.
    pub fn text_starts_with(text: &Symbol, prefix: &Symbol) -> Self {
        Self(ExprKind::TextStartsWith(text.clone(), prefix.clone()))
    }
    /// Slice past a previously matched prefix in the same UTF-16 units.
    pub fn text_after_prefix(text: &Symbol, prefix: &Symbol) -> Self {
        Self(ExprKind::TextAfterPrefix(text.clone(), prefix.clone()))
    }
    /// Test one literal suffix of a captured, well-formed string.
    pub fn text_ends_with(text: &Symbol, suffix: &Symbol) -> Self {
        Self(ExprKind::TextEndsWith(text.clone(), suffix.clone()))
    }
    /// Caller has checked this suffix on the same string.
    pub fn text_before_suffix(text: &Symbol, suffix: &Symbol) -> Self {
        Self(ExprKind::TextBeforeSuffix(text.clone(), suffix.clone()))
    }
    /// Only the selected expression evaluates.
    pub fn conditional(condition: Self, yes: Self, no: Self) -> Self {
        Self(ExprKind::Conditional(
            Box::new(condition),
            Box::new(yes),
            Box::new(no),
        ))
    }
    /// The checked or controlled-loop Number value, without exposing its binding.
    pub fn index_value(index: &NumericIndex) -> Self {
        Self(ExprKind::IndexValue(index.clone()))
    }
    /// Public record data. Computed string keys prevent __proto__ setter syntax.
    pub fn object(fields: Vec<(String, Self)>) -> Result<Self, BuildError> {
        let mut names = BTreeSet::new();
        for (name, _) in &fields {
            if !names.insert(name) {
                return Err(BuildError::DuplicateProperty(name.clone()));
            }
        }
        Ok(Self(ExprKind::Object(fields)))
    }
    /// One ordinary property observation using an owned, literal schema label.
    /// There is no optional chaining, own-property guard, coercion, copying or
    /// hidden reread. Getters/proxies/prototypes and exceptions remain observable.
    /// The caller supplies schema admission and all type/alias/effect facts.
    pub fn schema_field_read(object: &Symbol, field: &SchemaField) -> Self {
        Self::schema_path_read(object, std::slice::from_ref(field))
    }
    /// Ordinary literal property reads, rooted in a visible owned binding.
    /// Each use evaluates every segment again in order; no intermediate value
    /// is captured or cached. An empty path is just the root binding. Optional
    /// chaining, coercion, validation and alias/type facts are not supplied.
    pub fn schema_path_read(object: &Symbol, path: &[SchemaField]) -> Self {
        Self(ExprKind::SchemaPathRead(object.clone(), path.to_vec()))
    }
    /// Dedicated `Object.hasOwn(receiver, literal)` on an ordinary schema path.
    /// This observes proxy descriptor traps and propagates errors unchanged.
    /// It does not read the selected property's value or require a plain
    /// prototype; receiver path getters still execute on each occurrence.
    /// Object.hasOwn's standard global binding is an explicit ambient dependency.
    pub fn schema_path_has_own(object: &Symbol, path: &[SchemaField], field: &SchemaField) -> Self {
        Self(ExprKind::SchemaPathHasOwn(
            object.clone(),
            path.to_vec(),
            field.clone(),
        ))
    }
    /// Enumerate own, enumerable string keys via the explicit Object builtin.
    pub fn own_enumerable_keys(object: &Symbol) -> Self {
        Self(ExprKind::OwnEnumerableKeys(object.clone()))
    }
    /// A closed null literal, distinct from Rust Unit (`void 0`).
    pub fn null() -> Self {
        Self(ExprKind::Null)
    }
    /// Strict equality to null; undefined and null-like coercions do not match.
    pub fn is_null(value: &Symbol) -> Self {
        Self::binary(Binary::Equal, Self::local(value), Self::null())
    }
    /// Rust unit as a closed `void 0` AST expression, with no global lookup.
    pub fn unit() -> Self {
        Self(ExprKind::Unit)
    }
    /// Unary minus preserves the sign of zero.
    pub fn negate(value: Self) -> Self {
        Self(ExprKind::Negate(Box::new(value)))
    }

    pub fn i32(value: i32) -> Self {
        let magnitude = Self::number(value.unsigned_abs().into()).expect("exact i32 magnitude");
        if value < 0 {
            Self::negate(magnitude)
        } else {
            magnitude
        }
    }

    /// A binary64 constant supplied as bits. Keep the integer constructor's
    /// exactness restriction separate. Never depend on global NaN or Infinity.
    pub fn f64_bits(bits: u64) -> Self {
        let n = f64::from_bits(bits);
        if n.is_nan() {
            return Self::binary(Binary::Div, Self::i32(0), Self::i32(0));
        }
        let magnitude = if n.is_infinite() {
            Self::binary(Binary::Div, Self::i32(1), Self::i32(0))
        } else {
            Self(ExprKind::FiniteMagnitude(n.abs()))
        };
        if n.is_sign_negative() {
            Self::negate(magnitude)
        } else {
            magnitude
        }
    }

    /// Only exact nonnegative Number integers. Never round or switch to BigInt.
    pub fn number(value: u64) -> Result<Self, BuildError> {
        if value > MAX_SAFE_INTEGER {
            return Err(BuildError::InexactNumber);
        }
        Ok(Self(ExprKind::Number(value)))
    }
    /// An exact nonnegative BigInt literal through u128::MAX. The numeric input
    /// is formatted as canonical decimal data, never caller-supplied source.
    /// This constructs no global BigInt call and accepts no textual spelling.
    /// ```compile_fail
    /// use js_tooling::Expr;
    /// let injected = Expr::bigint("0n; arbitraryJavaScript()");
    /// ```
    pub fn bigint(value: u128) -> Self {
        Self(ExprKind::BigInt(value))
    }
    /// Closed primitive type test on an already bound value.
    pub fn is_bigint(value: &Symbol) -> Self {
        Self::typeof_is(Self::local(value), Typeof::BigInt)
    }
    /// Compare the result of evaluating one expression with a fixed `typeof` tag.
    pub fn typeof_is(value: Self, expected: Typeof) -> Self {
        Self(ExprKind::TypeofIs(Box::new(value), expected))
    }
    /// A fixed `Number.isInteger` call with one evaluation of its argument.
    pub fn is_integer(value: Self) -> Self {
        Self(ExprKind::IsInteger(Box::new(value)))
    }
    /// Fixed `Math.floor(left / right)` on captured operands. The caller checks
    /// the divisor and supplies the bounds needed for exact integer division.
    pub fn floor_div(left: &Symbol, right: &Symbol) -> Self {
        Self(ExprKind::FloorDiv(left.clone(), right.clone()))
    }
    /// A fixed Object.is comparison that evaluates its argument once.
    pub fn is_negative_zero(value: Self) -> Self {
        Self(ExprKind::IsNegativeZero(Box::new(value)))
    }
    /// A fixed `Array.isArray` call with one evaluation of its argument.
    pub fn is_array(value: Self) -> Self {
        Self(ExprKind::IsArray(Box::new(value)))
    }
    /// Ordinary JavaScript short-circuit conjunction.
    pub fn logical_and(left: Self, right: Self) -> Self {
        Self(ExprKind::Logical(
            LogicalOperator::And,
            Box::new(left),
            Box::new(right),
        ))
    }
    /// Ordinary JavaScript short-circuit disjunction.
    pub fn logical_or(left: Self, right: Self) -> Self {
        Self(ExprKind::Logical(
            LogicalOperator::Or,
            Box::new(left),
            Box::new(right),
        ))
    }
    /// Check a bound primitive string before its fixed `isWellFormed()` call.
    /// The standard String prototype method lookup retains normal JS semantics.
    pub fn well_formed_text(value: &Symbol) -> Self {
        Self(ExprKind::WellFormedText(value.clone()))
    }
    /// Ordinary JavaScript logical negation.
    pub fn logical_not(value: Self) -> Self {
        Self(ExprKind::LogicalNot(Box::new(value)))
    }
    /// Fixed Number conversion on a visible value. Typed lowering must first
    /// establish a BigInt input and an exactly representable target range.
    pub fn number_from_bigint(value: &Symbol) -> Self {
        Self(ExprKind::NumberFromBigInt(value.clone()))
    }
    /// Promote a canonical unsigned operand, either an exact Number or a BigInt.
    pub fn bigint_from_unsigned(value: &Symbol) -> Self {
        Self(ExprKind::BigIntFromUnsigned(value.clone()))
    }
    pub fn boolean(value: bool) -> Self {
        Self(ExprKind::Bool(value))
    }
    /// Data only: quoting/escaping is delegated to Oxc.
    pub fn string(value: impl Into<String>) -> Self {
        Self(ExprKind::String(value.into()))
    }
    pub fn local(symbol: &Symbol) -> Self {
        Self(ExprKind::Local(symbol.clone()))
    }
    pub fn binary(op: Binary, left: Self, right: Self) -> Self {
        Self(ExprKind::Binary(op, Box::new(left), Box::new(right)))
    }
    pub fn call(callee: Self, arguments: Vec<Self>) -> Self {
        Self(ExprKind::Call(Box::new(callee), arguments))
    }
}

#[derive(Debug, Clone, Copy)]
enum IndexForm {
    Separate,
    Combined,
}

/// An unforgeable statement label. It names one labelled `while (true)` or
/// block, is never a binding, and may only be targeted from inside it.
#[derive(Debug, Clone)]
pub struct Label(Symbol);

/// Opaque statement; nested bodies introduce lexical scopes.
#[derive(Debug, Clone)]
pub struct Stmt(StmtKind);
#[derive(Debug, Clone)]
enum StmtKind {
    FunctionGroup(Vec<Stmt>),
    Const(Symbol, Expr),
    Mutable(Symbol, Expr),
    Assign(Symbol, AssignmentOperator, Expr),
    RecordWrite(Symbol, u64, Expr),
    SchemaFieldWrite(Symbol, SchemaField, Expr),
    CheckedIndex(NumericIndex, Expr, u64, IndexForm),
    CheckedByteIndex(NumericIndex, Symbol, Expr),
    CheckedWireArray(Symbol, Symbol, Symbol, WireArrayOperation, Expr),
    IndexedWrite(Symbol, NumericIndex, Expr),
    While(Expr, Vec<Stmt>),
    LabeledLoop(Label, Vec<Stmt>),
    LabeledBlock(Label, Vec<Stmt>),
    Break(Label),
    ContinueLabel(Label),
    ForEachIndex(Expr, NumericIndex, Vec<Stmt>),
    Continue,
    Function(Symbol, Vec<Symbol>, Vec<Stmt>),
    Block(Vec<Stmt>),
    If(Expr, Vec<Stmt>, Option<Vec<Stmt>>),
    ReturnUndefinedIf(Expr),
    Return(Expr),
    Throw(Expr),
    Expression(Expr),
    RustPanic,
    ArrayCapacityPanic,
    InvalidRustValue,
    CheckUnsigned(Symbol, NumberAdmission),
    CheckUsizeBigInt(Symbol),
    CheckU64(Symbol),
    CheckI32(Symbol),
    CheckF64(Symbol),
    CheckBool(Symbol),
    CheckByteSlice(Symbol),
    CheckBorrowedText(Symbol),
}
#[derive(Debug, Clone, Copy)]
enum WireArrayOperation {
    Read,
    Remove,
}

#[derive(Debug, Clone, Copy)]
enum NumberAdmission {
    U8,
    U32,
    Usize32,
    SafeUsize64,
}
impl NumberAdmission {
    fn maximum(self) -> u64 {
        match self {
            Self::U8 => u64::from(u8::MAX),
            Self::U32 | Self::Usize32 => u64::from(u32::MAX),
            Self::SafeUsize64 => MAX_SAFE_INTEGER,
        }
    }
    fn message(self) -> &'static str {
        match self {
            Self::U8 => "Expected a Rust u8",
            Self::U32 => "Expected a Rust u32",
            Self::Usize32 | Self::SafeUsize64 => "Expected a Rust usize",
        }
    }
}
impl Stmt {
    /// A pure group of function declarations, allowing mutual references while
    /// capturing only values visible before the group. Non-functions refuse.
    pub fn function_group(functions: Vec<Stmt>) -> Self {
        Self(StmtKind::FunctionGroup(functions))
    }
    /// Closed noncoercing primitive scalar admission intrinsics.
    pub fn check_f64(value: &Symbol) -> Self {
        Self(StmtKind::CheckF64(value.clone()))
    }
    pub fn check_i32(value: &Symbol) -> Self {
        Self(StmtKind::CheckI32(value.clone()))
    }
    pub fn check_u32(value: &Symbol) -> Self {
        Self(StmtKind::CheckUnsigned(value.clone(), NumberAdmission::U32))
    }
    pub fn check_u8(value: &Symbol) -> Self {
        Self(StmtKind::CheckUnsigned(value.clone(), NumberAdmission::U8))
    }
    pub fn check_usize32(value: &Symbol) -> Self {
        Self(StmtKind::CheckUnsigned(
            value.clone(),
            NumberAdmission::Usize32,
        ))
    }
    /// The exact Number lane of a 64-bit usize. Larger values require BigInt.
    pub fn check_usize_number64(value: &Symbol) -> Self {
        Self(StmtKind::CheckUnsigned(
            value.clone(),
            NumberAdmission::SafeUsize64,
        ))
    }
    /// A Rust u64 always crosses the boundary as a primitive BigInt.
    pub fn check_u64(value: &Symbol) -> Self {
        Self(StmtKind::CheckU64(value.clone()))
    }
    /// Full unsigned 64-bit bounds before any Number conversion.
    pub fn check_usize_bigint64(value: &Symbol) -> Self {
        Self(StmtKind::CheckUsizeBigInt(value.clone()))
    }
    /// Exact production byte-view policy: instanceof Uint8Array and ordinary
    /// length <= u32::MAX. No copy, native-brand or prototype strengthening.
    pub fn check_byte_slice(value: &Symbol) -> Self {
        Self(StmtKind::CheckByteSlice(value.clone()))
    }
    /// Admit a primitive, well-formed string whose UTF-8 byte count fits in u32.
    pub fn check_borrowed_text(value: &Symbol) -> Self {
        Self(StmtKind::CheckBorrowedText(value.clone()))
    }
    pub fn check_bool(value: &Symbol) -> Self {
        Self(StmtKind::CheckBool(value.clone()))
    }
    /// Require the supplied structural predicate at a public Rust boundary.
    /// Evaluate it once, keeping its property effects and any original exception.
    /// A false predicate throws the fixed TypeError used by the Rust ABI.
    pub fn check_rust_value(predicate: Expr) -> Self {
        Self::if_else(
            Expr::logical_not(predicate),
            vec![Self(StmtKind::InvalidRustValue)],
            vec![],
        )
    }
    /// A token is valid only in the owning module's private WeakMap.
    pub fn check_map_token(store: Expr, token: &Symbol) -> Self {
        Self::if_then(
            Expr::logical_not(Expr::map_has(store, Expr::local(token))),
            vec![Self(StmtKind::InvalidRustValue)],
        )
    }
    /// Check a borrowed text argument with the module's shared predicate.
    pub fn check_text_argument(guard: &Symbol, value: &Symbol) -> Self {
        Self::if_then(
            Expr::logical_not(Expr::call(Expr::local(guard), vec![Expr::local(value)])),
            vec![Self(StmtKind::InvalidRustValue)],
        )
    }
    /// Fixed Rust panic intrinsic; no arbitrary global/constructor access.
    pub fn rust_panic() -> Self {
        Self(StmtKind::RustPanic)
    }
    /// Raise the engine's native RangeError for an unrepresentable array length.
    pub fn array_capacity_panic() -> Self {
        Self(StmtKind::ArrayCapacityPanic)
    }
    /// Evaluate source once, admit a primitive integer Number/BigInt in
    /// 0..upper_bound using full-width bounds, then normalize BigInt to Number.
    /// Invalid indices throw the fixed Rust panic without coercion. This binds
    /// the token in the current lexical scope; it proves no array-shape fact.
    pub fn checked_index(index: &NumericIndex, source: Expr, upper_bound: u32) -> Self {
        Self(StmtKind::CheckedIndex(
            index.clone(),
            source,
            u64::from(upper_bound),
            IndexForm::Separate,
        ))
    }
    /// Normalize the complete u32 domain, including u32::MAX. The caller
    /// must independently establish the receiver bound before element access.
    pub fn checked_word_index(index: &NumericIndex, source: Expr) -> Self {
        Self(StmtKind::CheckedIndex(
            index.clone(),
            source,
            1_u64 << 32,
            IndexForm::Separate,
        ))
    }
    /// The same opaque checked binding with shared full-width range tests.
    /// A u32 bound is exact as a Number even when compared with a BigInt.
    pub fn compact_checked_index(index: &NumericIndex, source: Expr, upper_bound: u32) -> Self {
        Self(StmtKind::CheckedIndex(
            index.clone(),
            source,
            u64::from(upper_bound),
            IndexForm::Combined,
        ))
    }
    /// Evaluate an index once and check its full primitive Number/BigInt value
    /// against the admitted view's ordinary length before conversion/read.
    /// The token is numeric only: the caller must use this same view without
    /// reassignment between this check and indexed_read, as with checked_index.
    pub fn checked_byte_index(index: &NumericIndex, slice: &Symbol, source: Expr) -> Self {
        Self(StmtKind::CheckedByteIndex(
            index.clone(),
            slice.clone(),
            source,
        ))
    }
    /// Bind one element of a captured array after its ordinary length check.
    /// Use captured immutable bindings for the array and a nonnegative integer
    /// Number or BigInt index. The caller supplies the index representation fact.
    /// The comparison observes `length` once and the lookup uses the original
    /// index. Property observations can throw and retain their original effects.
    pub fn checked_array_read(destination: &Symbol, array: &Symbol, index: &Symbol) -> Self {
        ArrayLength::default().index(destination, array, index)
    }
    /// Read from a captured wire array using [Self::checked_array_read].
    pub fn checked_wire_array_read(destination: &Symbol, array: &Symbol, index: &Symbol) -> Self {
        Self::checked_array_read(destination, array, index)
    }
    /// Bind the removed element after the same captured-operand length check
    /// as `checked_wire_array_read`. Use one ordinary `array.splice(index, 1)`
    /// call and one result lookup. The original index reaches the method.
    pub fn checked_wire_array_remove(destination: &Symbol, array: &Symbol, index: &Symbol) -> Self {
        ArrayLength::default().remove(destination, array, index)
    }
    /// Write through a checked numeric token. The array binding need not be
    /// mutable: this changes a property, not the binding or token value.
    pub fn indexed_write(array: &Symbol, index: &NumericIndex, value: Expr) -> Self {
        Self(StmtKind::IndexedWrite(array.clone(), index.clone(), value))
    }
    /// Lexically scoped mutable binding. Assignment still requires its owned symbol.
    pub fn mutable(symbol: &Symbol, value: Expr) -> Self {
        Self(StmtKind::Mutable(symbol.clone(), value))
    }
    pub fn assign(symbol: &Symbol, value: Expr) -> Self {
        Self(StmtKind::Assign(
            symbol.clone(),
            AssignmentOperator::Assign,
            value,
        ))
    }
    /// Add to an owned mutable binding using ordinary JavaScript `+=`.
    pub fn add_assign(symbol: &Symbol, value: Expr) -> Self {
        Self(StmtKind::Assign(
            symbol.clone(),
            AssignmentOperator::Addition,
            value,
        ))
    }
    /// Write one exact ordinal of a visible local record. This does not rebind
    /// the local and supplies no heap/type/bounds or public-input admission.
    /// Target ownership and lexical visibility are checked by finish().
    pub fn record_write(record: &Symbol, field: usize, value: Expr) -> Result<Self, BuildError> {
        let index = u64::try_from(field).map_err(|_| BuildError::InexactNumber)?;
        Expr::number(index)?;
        Ok(Self(StmtKind::RecordWrite(record.clone(), index, value)))
    }
    /// An ordinary assignment to an admitted field on a visible local object.
    /// Getters, setters, proxies and thrown values retain native JS semantics.
    pub fn schema_field_write(record: &Symbol, field: &SchemaField, value: Expr) -> Self {
        Self(StmtKind::SchemaFieldWrite(
            record.clone(),
            field.clone(),
            value,
        ))
    }
    pub fn while_(test: Expr, body: Vec<Self>) -> Self {
        Self(StmtKind::While(test, body))
    }
    /// Iterate numeric indices with a controlled local counter and an ordinary
    /// `index < array.length` test on every iteration. The opaque index token
    /// is scoped to the body. Length observations and comparison effects follow
    /// JavaScript semantics. A dense array or stable length is a caller fact.
    pub fn for_each_index(array: &Symbol, index: &NumericIndex, body: Vec<Self>) -> Self {
        ArrayLength::default().each(array, index, body)
    }
    pub fn continue_() -> Self {
        Self(StmtKind::Continue)
    }
    /// `label: while (true) { body }`. Only `continue label`, `break label`
    /// or an outer transfer leaves it; falling off the body repeats it.
    pub fn labeled_loop(label: &Label, body: Vec<Self>) -> Self {
        Self(StmtKind::LabeledLoop(label.clone(), body))
    }
    /// `label: { body }`. `break label` resumes after the block.
    pub fn labeled_block(label: &Label, body: Vec<Self>) -> Self {
        Self(StmtKind::LabeledBlock(label.clone(), body))
    }
    /// `break label` to an enclosing labelled loop or block in this function.
    pub fn break_to(label: &Label) -> Self {
        Self(StmtKind::Break(label.clone()))
    }
    /// `continue label` to an enclosing labelled loop in this function.
    pub fn continue_to(label: &Label) -> Self {
        Self(StmtKind::ContinueLabel(label.clone()))
    }
    pub fn constant(symbol: &Symbol, value: Expr) -> Self {
        Self(StmtKind::Const(symbol.clone(), value))
    }
    pub fn function(symbol: &Symbol, parameters: Vec<Symbol>, body: Vec<Self>) -> Self {
        Self(StmtKind::Function(symbol.clone(), parameters, body))
    }
    pub fn block(body: Vec<Self>) -> Self {
        Self(StmtKind::Block(body))
    }
    pub fn if_else(condition: Expr, yes: Vec<Self>, no: Vec<Self>) -> Self {
        Self(StmtKind::If(condition, yes, Some(no)))
    }
    /// A lexical branch without an alternate. Existing if_else callers
    /// retain their explicit else block even when it is empty.
    pub fn if_then(condition: Expr, yes: Vec<Self>) -> Self {
        Self(StmtKind::If(condition, yes, None))
    }
    pub fn return_(value: Expr) -> Self {
        Self(StmtKind::Return(value))
    }
    pub fn throw(value: Expr) -> Self {
        Self(StmtKind::Throw(value))
    }
    pub fn expression(value: Expr) -> Self {
        Self(StmtKind::Expression(value))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildError {
    DuplicateProperty(String),
    EmptyEnumTags,
    DuplicateEnumTag(u32),
    NonFunctionInGroup,
    InvalidName(String),
    InexactNumber,
    ForeignSymbol,
    ForeignSchemaField,
    UncapturedWireOperand(String),
    DuplicateBinding(String),
    OutOfScope(String),
    ReturnOutsideFunction,
    ContinueOutsideLoop,
    UnknownLabel(String),
    ImmutableAssignment(String),
    DuplicateExport(String),
    DuplicateImport(String),
    InvalidSpecifier(String),
    Tooling(String),
    BindingMismatch,
}
impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for BuildError {}

/// A checked generated module. Its source is output only, never an AST input.
#[derive(Debug)]
pub struct GeneratedModule {
    source: String,
    scopes: ScopeReport,
}
impl GeneratedModule {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn scopes(&self) -> &ScopeReport {
        &self.scopes
    }
}

#[derive(Debug)]
struct NamedImport {
    specifier: String,
    exported: String,
    local: Symbol,
}

/// Allocates unique symbols and finishes a restricted JavaScript module.
/// Only explicit named imports are exposed; no arbitrary globals, namespace or
/// dynamic imports, dynamic property keys, eval, or raw AST/source injection.
/// Literal schema-field reads require explicit caller admission.
/// This is a syntax subset, not a Rust type/effect or capability checker.
///
/// ```
/// use js_tooling::{Expr, ModuleBuilder, Stmt};
/// let mut module = ModuleBuilder::new();
/// let answer = module.symbol("answer")?;
/// let output = module.finish(
///     vec![Stmt::constant(&answer, Expr::number(42)?)],
///     vec![("answer".into(), answer)],
/// )?;
/// assert!(output.scopes().unresolved.is_empty());
/// # Ok::<(), js_tooling::BuildError>(())
/// ```
///
/// ```compile_fail
/// use js_tooling::generate_module; // Raw Oxc generation is private too.
/// ```
/// ```compile_fail
/// use js_tooling::ast; // Low-level Oxc AST access is deliberately private.
/// ```
#[derive(Debug, Default)]
pub struct ModuleBuilder {
    owner: Arc<()>,
    next: usize,
    short_names: bool,
    imports: Vec<NamedImport>,
}
impl ModuleBuilder {
    pub fn new() -> Self {
        Self::default()
    }
    /// Keep symbol identity and validation, but omit internal spelling hints.
    /// The dollar prefix keeps generated names separate from all intrinsics.
    pub fn with_short_names() -> Self {
        Self {
            short_names: true,
            ..Self::default()
        }
    }
    /// Register an already-admitted schema label as literal data. This does
    /// not validate a host schema or authorize a read; the trusted caller does.
    /// Labels need not be JavaScript identifiers and never become source text.
    pub fn admit_schema_field(&self, label: impl Into<String>) -> SchemaField {
        SchemaField {
            owner: self.owner.clone(),
            name: label.into(),
        }
    }
    pub fn symbol(&mut self, hint: &str) -> Result<Symbol, BuildError> {
        validate_binding_name(hint)?;
        let id = self.next;
        self.next += 1;
        Ok(Symbol {
            owner: self.owner.clone(),
            id,
            name: if self.short_names {
                const LETTERS: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
                match LETTERS.get(id) {
                    Some(&letter) => format!("${}", char::from(letter)),
                    None => format!("${}", id - LETTERS.len()),
                }
            } else {
                format!("$s{id}_{hint}")
            },
        })
    }
    /// The map certificate identifies the module-private store and the
    /// constructor's binders by these three names. Neither allocator emits
    /// them for ordinary symbols. The finished scope check rejects duplicates.
    pub fn map_store_symbols(&mut self) -> Result<[Symbol; 3], BuildError> {
        let mut symbols = [
            self.symbol("maps")?,
            self.symbol("store")?,
            self.symbol("token")?,
        ];
        for (symbol, name) in symbols.iter_mut().zip(["$maps", "store", "token"]) {
            symbol.name = name.into();
        }
        Ok(symbols)
    }
    /// Bind a named ESM export to a fresh immutable, module-owned local.
    /// Export names use the same restricted IdentifierName policy as exports,
    /// including keywords. The specifier is literal data, never source text.
    /// All imports are module-visible before the body, in registration order.
    /// This does not resolve/authorize/evaluate modules or establish imported
    /// signatures, purity, deep immutability, or capability/effect policy. ESM
    /// bindings remain live; direct writes/rebinding through this symbol are
    /// rejected, but alias/object effects are not analyzed here.
    pub fn import_named(
        &mut self,
        specifier: &str,
        exported_name: &str,
        local_hint: &str,
    ) -> Result<Symbol, BuildError> {
        validate_export_name(exported_name)?;
        let local = self.symbol(local_hint)?;
        self.imports.push(NamedImport {
            specifier: specifier.into(),
            exported: exported_name.into(),
            local: local.clone(),
        });
        Ok(local)
    }
    /// Import one named binding from a relative ES module, as a fresh local
    /// symbol bound for the whole module. The specifier must be a relative
    /// `./` or `../` path to a `.mjs`/`.js` file using only ASCII letters,
    /// digits, `_`, `-`, `.` and `/` segments. Each (specifier, name) pair is
    /// imported at most once.
    ///
    /// ```
    /// use js_tooling::{Expr, ModuleBuilder, Stmt};
    /// let mut module = ModuleBuilder::new();
    /// let tick = module.import("./host.mjs", "tick", "host")?;
    /// let run = module.symbol("run")?;
    /// let output = module.finish(
    ///     vec![Stmt::function(&run, vec![], vec![Stmt::return_(Expr::call(Expr::local(&tick), vec![]))])],
    ///     vec![("run".into(), run)],
    /// )?;
    /// assert!(output.source().starts_with("import { tick as $s0_host } from \"./host.mjs\";"));
    /// # Ok::<(), js_tooling::BuildError>(())
    /// ```
    pub fn import(
        &mut self,
        specifier: &str,
        imported: &str,
        hint: &str,
    ) -> Result<Symbol, BuildError> {
        validate_specifier(specifier)?;
        validate_export_name(imported)?;
        if self
            .imports
            .iter()
            .any(|import| import.specifier == specifier && import.exported == imported)
        {
            return Err(BuildError::DuplicateImport(format!(
                "{specifier}#{imported}"
            )));
        }
        let symbol = self.symbol(hint)?;
        self.imports.push(NamedImport {
            specifier: specifier.into(),
            exported: imported.into(),
            local: symbol.clone(),
        });
        Ok(symbol)
    }
    /// Mint a fresh statement label. Labels share the symbol counter, so their
    /// spelling never collides with a binding, but they are not bindings.
    pub fn label(&mut self, hint: &str) -> Result<Label, BuildError> {
        Ok(Label(self.symbol(hint)?))
    }
    /// Mint an opaque unbound index token; only checked_index may bind it.
    pub fn numeric_index(&mut self, hint: &str) -> Result<NumericIndex, BuildError> {
        Ok(NumericIndex(self.symbol(hint)?))
    }
    /// Validates lexical use before printing. Declarations are admitted in order;
    /// function self-recursion and pure declaration groups are allowed. Other
    /// forward references are conservatively refused. Each symbol can bind once, even across disjoint scopes.
    pub fn finish(
        self,
        body: Vec<Stmt>,
        exports: Vec<(String, Symbol)>,
    ) -> Result<GeneratedModule, BuildError> {
        let mut validator = Validator {
            owner: &self.owner,
            bound: BTreeSet::new(),
            expected: BTreeMap::new(),
            globals: BTreeSet::new(),
            mutable: BTreeSet::new(),
            imported: self.imports.iter().map(|import| import.local.id).collect(),
            loop_depth: 0,
            labels: vec![],
            used_labels: BTreeSet::new(),
        };
        let mut visible = BTreeSet::new();
        for import in &self.imports {
            validator.bind(&import.local, &mut visible)?;
        }
        validator.statements(&body, &mut visible, false)?;
        let mut names = BTreeSet::new();
        for (name, symbol) in &exports {
            validate_export_name(name)?;
            if !names.insert(name) {
                return Err(BuildError::DuplicateExport(name.clone()));
            }
            validator.reference(symbol, &visible)?;
        }
        let allocator = Allocator::default();
        let ast = AstBuilder::new_fresh(&allocator);
        let mut statements = lower_statements(&body, &ast);
        // Leave the zero-import construction path and all symbol allocation
        // unchanged. Imports themselves are native owned Oxc declarations.
        if !self.imports.is_empty() {
            let mut prefixed = ArenaVec::new_in(&ast);
            for import in &self.imports {
                let specifier = ImportDeclarationSpecifier::new_import_specifier(
                    SPAN,
                    ModuleExportName::new_identifier_name(
                        SPAN,
                        Ident::from_str_in(&import.exported, &ast),
                        &ast,
                    ),
                    BindingIdentifier::new(
                        SPAN,
                        Ident::from_str_in(&import.local.name, &ast),
                        &ast,
                    ),
                    ImportOrExportKind::Value,
                    &ast,
                );
                prefixed.push(Statement::new_import_declaration(
                    SPAN,
                    Some(ArenaVec::from_array_in([specifier], &ast)),
                    StringLiteral::new(
                        SPAN,
                        oxc::str::JSStr::from_str_in(&import.specifier, &ast),
                        None,
                        &ast,
                    ),
                    None,
                    None,
                    ImportOrExportKind::Value,
                    &ast,
                ));
            }
            prefixed.extend(statements);
            statements = prefixed;
        }
        for (name, symbol) in &exports {
            let specifier = ExportSpecifier::new(
                SPAN,
                ModuleExportName::new_identifier_reference(
                    SPAN,
                    Ident::from_str_in(&symbol.name, &ast),
                    &ast,
                ),
                ModuleExportName::new_identifier_name(SPAN, Ident::from_str_in(name, &ast), &ast),
                ImportOrExportKind::Value,
                &ast,
            );
            statements.push(Statement::new_export_named_declaration(
                SPAN,
                ArenaVec::from_array_in([specifier], &ast),
                ImportOrExportKind::Value,
                &ast,
            ));
        }
        let program = Program::new(
            SPAN,
            SourceType::mjs(),
            "",
            ArenaVec::new_in(&ast),
            None,
            ArenaVec::new_in(&ast),
            statements,
            &ast,
        );
        let (source, scopes) =
            generate_module(&program).map_err(|error| BuildError::Tooling(error.to_string()))?;
        let actual: BTreeMap<_, _> = scopes
            .bindings
            .iter()
            .map(|b| (b.name.clone(), b.references.len()))
            .collect();
        if scopes.unresolved != validator.globals.into_iter().collect::<Vec<_>>()
            || actual.len() != scopes.bindings.len()
            || actual != validator.expected
        {
            return Err(BuildError::BindingMismatch);
        }
        Ok(GeneratedModule { source, scopes })
    }
}

/// Validate the restricted ASCII IdentifierName accepted for module export names.
/// Keywords are legal aliases here; local binding hints retain their stricter policy.
/// This accepts no quoted names, source fragments, escapes or arbitrary properties.
pub fn validate_export_name(name: &str) -> Result<(), BuildError> {
    let mut chars = name.chars();
    let start = |c: char| c.is_ascii_alphabetic() || c == '_' || c == '$';
    if chars.next().is_some_and(start) && chars.all(|c| start(c) || c.is_ascii_digit()) {
        Ok(())
    } else {
        Err(BuildError::InvalidName(name.into()))
    }
}

/// Relative `.mjs`/`.js` module paths only: no bare packages, URLs, queries,
/// escapes, quotes, empty or `.`-only file names, or backslashes.
fn validate_specifier(specifier: &str) -> Result<(), BuildError> {
    let invalid = || BuildError::InvalidSpecifier(specifier.into());
    let rest = specifier
        .strip_prefix("./")
        .or_else(|| specifier.strip_prefix("../"))
        .ok_or_else(invalid)?;
    let mut segments: Vec<&str> = rest.split('/').collect();
    let file = segments.pop().ok_or_else(invalid)?;
    let stem = file
        .strip_suffix(".mjs")
        .or_else(|| file.strip_suffix(".js"))
        .ok_or_else(invalid)?;
    let plain = |segment: &str| {
        !segment.is_empty()
            && segment
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
    };
    if !plain(stem) || stem.chars().all(|c| c == '.') {
        return Err(invalid());
    }
    for segment in segments {
        if segment != ".." && (!plain(segment) || segment.chars().all(|c| c == '.')) {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Check a strict module binding, including names of exported functions.
pub fn validate_binding_name(name: &str) -> Result<(), BuildError> {
    validate_export_name(name)?;
    let reserved = matches!(
        name,
        "await"
            | "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "import"
            | "in"
            | "instanceof"
            | "new"
            | "null"
            | "return"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
            | "let"
            | "static"
            | "implements"
            | "interface"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "eval"
            | "arguments"
    );
    if reserved {
        Err(BuildError::InvalidName(name.into()))
    } else {
        Ok(())
    }
}

fn checked_index_statements(
    index: &NumericIndex,
    source: Expr,
    upper_bound: u64,
    form: IndexForm,
) -> Vec<Stmt> {
    let value = &index.0;
    let reject = |test| Stmt::if_else(test, vec![Stmt::rust_panic()], vec![]);
    if matches!(form, IndexForm::Combined) {
        // Keep the type test first. No hostile value reaches the relational
        // operators, and no BigInt is converted before both range checks.
        let invalid_type = Expr::logical_not(Expr::logical_or(
            Expr::is_bigint(value),
            Expr::is_integer(Expr::local(value)),
        ));
        let negative = Expr::binary(
            Binary::Less,
            Expr::local(value),
            Expr::number(0).expect("zero"),
        );
        let outside = Expr::binary(
            Binary::GreaterEqual,
            Expr::local(value),
            Expr::number(upper_bound).expect("exact index bound"),
        );
        return vec![
            Stmt::mutable(value, source),
            Stmt::if_then(
                Expr::logical_or(Expr::logical_or(invalid_type, negative), outside),
                vec![Stmt::rust_panic()],
            ),
            Stmt::if_then(
                Expr::is_bigint(value),
                vec![Stmt::assign(value, Expr::number_from_bigint(value))],
            ),
        ];
    }
    let bounds = |bigint: bool| {
        vec![
            reject(Expr::binary(
                Binary::Less,
                Expr::local(value),
                if bigint {
                    Expr::bigint(0)
                } else {
                    Expr::number(0).expect("exact zero")
                },
            )),
            reject(Expr::binary(
                Binary::GreaterEqual,
                Expr::local(value),
                if bigint {
                    Expr::bigint(u128::from(upper_bound))
                } else {
                    Expr::number(upper_bound).expect("exact index bound")
                },
            )),
        ]
    };
    let mut wide = bounds(true);
    wide.push(Stmt::assign(value, Expr::number_from_bigint(value)));
    vec![
        Stmt::mutable(value, source),
        Stmt::if_else(
            Expr::is_bigint(value),
            wide,
            vec![Stmt::if_else(
                Expr::is_integer(Expr::local(value)),
                bounds(false),
                vec![Stmt::rust_panic()],
            )],
        ),
    ]
}

fn checked_byte_index_statements(index: &NumericIndex, slice: &Symbol, source: Expr) -> Vec<Stmt> {
    let value = &index.0;
    let reject = |test| Stmt::if_else(test, vec![Stmt::rust_panic()], vec![]);
    let bounds = |bigint: bool| {
        vec![
            reject(Expr::binary(
                Binary::Less,
                Expr::local(value),
                if bigint {
                    Expr::bigint(0)
                } else {
                    Expr::number(0).expect("exact zero")
                },
            )),
            // A guard-admitted ordinary view length is a safe Number <= u32::MAX.
            // Mixed BigInt/Number relational comparison checks the full integer;
            // it does not round the BigInt through Number before this bound check.
            reject(Expr::binary(
                Binary::GreaterEqual,
                Expr::local(value),
                Expr::byte_slice_length(slice),
            )),
        ]
    };
    let mut wide = bounds(true);
    wide.push(Stmt::assign(value, Expr::number_from_bigint(value)));
    vec![
        Stmt::mutable(value, source),
        Stmt::if_else(
            Expr::is_bigint(value),
            wide,
            vec![Stmt::if_else(
                Expr::is_integer(Expr::local(value)),
                bounds(false),
                vec![Stmt::rust_panic()],
            )],
        ),
    ]
}

fn checked_wire_array_statements(
    destination: &Symbol,
    array: &Symbol,
    index: &Symbol,
    operation: WireArrayOperation,
    length: &Expr,
) -> [Stmt; 2] {
    let value = match operation {
        WireArrayOperation::Read => Expr(ExprKind::IndexedRead(array.clone(), index.clone())),
        WireArrayOperation::Remove => {
            Expr::record_field(Expr(ExprKind::SpliceOne(array.clone(), index.clone())), 0)
                .expect("exact zero")
        }
    };
    [
        Stmt::if_else(
            Expr::binary(Binary::GreaterEqual, Expr::local(index), length.clone()),
            vec![Stmt::rust_panic()],
            vec![],
        ),
        Stmt::constant(destination, value),
    ]
}

struct Validator<'a> {
    owner: &'a Arc<()>,
    bound: BTreeSet<usize>,
    expected: BTreeMap<String, usize>,
    globals: BTreeSet<String>,
    mutable: BTreeSet<usize>,
    imported: BTreeSet<usize>,
    loop_depth: usize,
    /// Enclosing labels of the current function: (id, labels a loop).
    labels: Vec<(usize, bool)>,
    used_labels: BTreeSet<usize>,
}
impl Validator<'_> {
    fn owned(&self, symbol: &Symbol) -> Result<(), BuildError> {
        if Arc::ptr_eq(self.owner, &symbol.owner) {
            Ok(())
        } else {
            Err(BuildError::ForeignSymbol)
        }
    }
    fn bind(&mut self, symbol: &Symbol, visible: &mut BTreeSet<usize>) -> Result<(), BuildError> {
        self.owned(symbol)?;
        if !self.bound.insert(symbol.id) {
            return Err(BuildError::DuplicateBinding(symbol.name.clone()));
        }
        visible.insert(symbol.id);
        self.expected.insert(symbol.name.clone(), 0);
        Ok(())
    }
    fn reference(&mut self, symbol: &Symbol, visible: &BTreeSet<usize>) -> Result<(), BuildError> {
        self.owned(symbol)?;
        if !visible.contains(&symbol.id) {
            return Err(BuildError::OutOfScope(symbol.name.clone()));
        }
        *self
            .expected
            .get_mut(&symbol.name)
            .expect("visible symbols were bound") += 1;
        Ok(())
    }
    fn schema_path(
        &mut self,
        object: &Symbol,
        path: &[SchemaField],
        visible: &BTreeSet<usize>,
    ) -> Result<(), BuildError> {
        for field in path {
            if !Arc::ptr_eq(self.owner, &field.owner) {
                return Err(BuildError::ForeignSchemaField);
            }
        }
        self.reference(object, visible)
    }
    fn expr(&mut self, expr: &Expr, visible: &BTreeSet<usize>) -> Result<(), BuildError> {
        match &expr.0 {
            ExprKind::NamedFunction(decl) => {
                // Reuse the declaration checks without leaking its binding.
                self.statements(
                    std::slice::from_ref(decl.as_ref()),
                    &mut visible.clone(),
                    false,
                )
            }
            ExprKind::Record(fields) => {
                for field in fields {
                    self.expr(field, visible)?;
                }
                Ok(())
            }
            ExprKind::Object(fields) => {
                for (_, value) in fields {
                    self.expr(value, visible)?;
                }
                Ok(())
            }
            ExprKind::RecordField(record, _) => self.expr(record, visible),
            ExprKind::SchemaPathRead(object, path) => self.schema_path(object, path, visible),
            ExprKind::SchemaPathHasOwn(object, path, field) => {
                self.globals.insert("Object".into());
                if !Arc::ptr_eq(self.owner, &field.owner) {
                    return Err(BuildError::ForeignSchemaField);
                }
                self.schema_path(object, path, visible)
            }
            ExprKind::OwnEnumerableKeys(object) => {
                self.globals.insert("Object".into());
                self.reference(object, visible)
            }
            ExprKind::NewMap { weak } => {
                self.globals
                    .insert(if *weak { "WeakMap" } else { "Map" }.into());
                Ok(())
            }
            ExprKind::MapMember(receiver, _) => self.expr(receiver, visible),
            ExprKind::ArrayPop(array) => self.reference(array, visible),
            ExprKind::ArrayRepeat(params, args) => {
                self.globals.insert("Array".into());
                let mut inner = visible.clone();
                for param in params.iter() {
                    self.bind(param, &mut inner)?;
                    self.reference(param, &inner)?;
                }
                for arg in args.iter() {
                    self.expr(arg, visible)?;
                }
                Ok(())
            }
            ExprKind::ArrayPushOne(array, value) => {
                self.reference(array, visible)?;
                self.expr(value, visible)
            }
            ExprKind::IndexedRead(array, index) | ExprKind::SpliceOne(array, index) => {
                self.reference(array, visible)?;
                self.reference(index, visible)
            }
            ExprKind::IndexValue(index) => self.reference(&index.0, visible),
            ExprKind::ByteSliceLength(slice)
            | ExprKind::TextFirstUnit(slice)
            | ExprKind::TextFirstPoint(slice) => self.reference(slice, visible),
            ExprKind::TextScalarSlice(text, _) => {
                self.reference(text, visible)?;
                self.reference(text, visible)
            }
            ExprKind::StrAsBytes(text) => {
                self.globals.insert("TextEncoder".into());
                self.reference(text, visible)
            }
            ExprKind::TextLastUnit(text) => {
                // Both references in text[text.length - 1] resolve to this binding.
                self.reference(text, visible)?;
                self.reference(text, visible)
            }
            ExprKind::TextCodeUnit(text, index) => {
                self.reference(text, visible)?;
                self.reference(&index.0, visible)
            }
            ExprKind::TextBeforeSuffix(text, suffix) => {
                self.reference(text, visible)?;
                self.reference(text, visible)?;
                self.reference(suffix, visible)
            }
            ExprKind::TextAfter(text, position, pattern) => {
                self.reference(text, visible)?;
                self.reference(position, visible)?;
                self.reference(pattern, visible)
            }
            ExprKind::TextIndexOf(text, prefix)
            | ExprKind::TextBefore(text, prefix)
            | ExprKind::TextEndsWith(text, prefix)
            | ExprKind::TextStartsWith(text, prefix)
            | ExprKind::TextAfterPrefix(text, prefix) => {
                self.reference(text, visible)?;
                self.reference(prefix, visible)
            }
            ExprKind::Conditional(test, yes, no) => {
                self.expr(test, visible)?;
                self.expr(yes, visible)?;
                self.expr(no, visible)
            }
            ExprKind::IsNegativeZero(value) => {
                self.globals.insert("Object".into());
                self.expr(value, visible)
            }
            ExprKind::IsInteger(value) => {
                self.globals.insert("Number".into());
                self.expr(value, visible)
            }
            ExprKind::FloorDiv(left, right) => {
                self.globals.insert("Math".into());
                self.reference(left, visible)?;
                self.reference(right, visible)
            }
            ExprKind::IsArray(value) => {
                self.globals.insert("Array".into());
                self.expr(value, visible)
            }
            ExprKind::Local(symbol) => self.reference(symbol, visible),
            ExprKind::Negate(value)
            | ExprKind::TypeofIs(value, _)
            | ExprKind::LogicalNot(value) => self.expr(value, visible),
            ExprKind::WellFormedText(value) => {
                self.reference(value, visible)?;
                self.reference(value, visible)
            }
            ExprKind::NumberFromBigInt(symbol) => {
                self.globals.insert("Number".into());
                self.reference(symbol, visible)
            }
            ExprKind::BigIntFromUnsigned(symbol) => {
                self.globals.insert("BigInt".into());
                self.reference(symbol, visible)
            }
            ExprKind::Binary(_, left, right) | ExprKind::Logical(_, left, right) => {
                self.expr(left, visible)?;
                self.expr(right, visible)
            }
            ExprKind::Call(callee, args) => {
                self.expr(callee, visible)?;
                for arg in args {
                    self.expr(arg, visible)?;
                }
                Ok(())
            }
            ExprKind::Unit
            | ExprKind::Null
            | ExprKind::FiniteMagnitude(_)
            | ExprKind::Number(_)
            | ExprKind::BigInt(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_) => Ok(()),
        }
    }
    fn statements(
        &mut self,
        body: &[Stmt],
        visible: &mut BTreeSet<usize>,
        in_function: bool,
    ) -> Result<(), BuildError> {
        for statement in body {
            match &statement.0 {
                StmtKind::FunctionGroup(functions) => {
                    for function in functions {
                        let StmtKind::Function(symbol, _, _) = &function.0 else {
                            return Err(BuildError::NonFunctionInGroup);
                        };
                        self.bind(symbol, visible)?;
                    }
                    for function in functions {
                        let StmtKind::Function(_, params, body) = &function.0 else {
                            unreachable!("group checked");
                        };
                        let mut inner = visible.clone();
                        for param in params {
                            self.bind(param, &mut inner)?;
                        }
                        let outer_depth = self.loop_depth;
                        self.loop_depth = 0;
                        self.statements(body, &mut inner, true)?;
                        self.loop_depth = outer_depth;
                    }
                }
                StmtKind::CheckedIndex(index, source, upper_bound, form) => {
                    self.statements(
                        &checked_index_statements(index, source.clone(), *upper_bound, *form),
                        visible,
                        in_function,
                    )?;
                }
                StmtKind::CheckedByteIndex(index, slice, source) => {
                    self.statements(
                        &checked_byte_index_statements(index, slice, source.clone()),
                        visible,
                        in_function,
                    )?;
                }
                StmtKind::CheckedWireArray(destination, array, index, operation, length) => {
                    for operand in [array, index] {
                        self.owned(operand)?;
                        if self.mutable.contains(&operand.id) || self.imported.contains(&operand.id)
                        {
                            return Err(BuildError::UncapturedWireOperand(operand.name.clone()));
                        }
                    }
                    self.statements(
                        &checked_wire_array_statements(
                            destination,
                            array,
                            index,
                            *operation,
                            length,
                        ),
                        visible,
                        in_function,
                    )?;
                }
                StmtKind::IndexedWrite(array, index, value) => {
                    self.reference(array, visible)?;
                    if self.imported.contains(&array.id) {
                        return Err(BuildError::ImmutableAssignment(array.name.clone()));
                    }
                    self.reference(&index.0, visible)?;
                    self.expr(value, visible)?;
                }
                StmtKind::ArrayCapacityPanic => {}
                StmtKind::RustPanic => {
                    self.globals.insert("Error".into());
                }
                StmtKind::InvalidRustValue => {
                    self.globals.insert("TypeError".into());
                }
                StmtKind::CheckI32(value) => {
                    for _ in 0..4 {
                        self.reference(value, visible)?;
                    }
                    self.globals
                        .extend(["Number".into(), "RangeError".into(), "Object".into()]);
                }
                StmtKind::CheckUnsigned(value, _) => {
                    // The intrinsic references its argument in three expressions.
                    for _ in 0..3 {
                        self.reference(value, visible)?;
                    }
                    self.globals.extend(["Number".into(), "RangeError".into()]);
                }
                StmtKind::CheckUsizeBigInt(value) | StmtKind::CheckU64(value) => {
                    for _ in 0..3 {
                        self.reference(value, visible)?;
                    }
                    self.globals.insert("RangeError".into());
                }
                StmtKind::CheckByteSlice(value) => {
                    self.reference(value, visible)?;
                    self.reference(value, visible)?;
                    self.globals
                        .extend(["Uint8Array".into(), "TypeError".into()]);
                }
                StmtKind::CheckBorrowedText(value) => {
                    for _ in 0..4 {
                        self.reference(value, visible)?;
                    }
                    self.globals
                        .extend(["TextEncoder".into(), "TypeError".into()]);
                }
                StmtKind::CheckBool(value) | StmtKind::CheckF64(value) => {
                    self.reference(value, visible)?;
                    self.globals.insert("TypeError".into());
                }
                StmtKind::Mutable(symbol, expr) => {
                    self.expr(expr, visible)?;
                    self.bind(symbol, visible)?;
                    self.mutable.insert(symbol.id);
                }
                StmtKind::Assign(symbol, _, expr) => {
                    self.reference(symbol, visible)?;
                    if !self.mutable.contains(&symbol.id) {
                        return Err(BuildError::ImmutableAssignment(symbol.name.clone()));
                    }
                    self.expr(expr, visible)?;
                }
                StmtKind::SchemaFieldWrite(record, field, value) => {
                    self.schema_path(record, std::slice::from_ref(field), visible)?;
                    if self.imported.contains(&record.id) {
                        return Err(BuildError::ImmutableAssignment(record.name.clone()));
                    }
                    self.expr(value, visible)?;
                }
                StmtKind::RecordWrite(record, _, value) => {
                    self.reference(record, visible)?;
                    if self.imported.contains(&record.id) {
                        return Err(BuildError::ImmutableAssignment(record.name.clone()));
                    }
                    self.expr(value, visible)?;
                }
                StmtKind::While(test, body) => {
                    self.expr(test, visible)?;
                    self.loop_depth += 1;
                    self.statements(body, &mut visible.clone(), in_function)?;
                    self.loop_depth -= 1;
                }
                StmtKind::ForEachIndex(length, index, body) => {
                    self.expr(length, visible)?;
                    let mut inner = visible.clone();
                    self.bind(&index.0, &mut inner)?;
                    // Condition and the two update references; the controlled
                    // update is not a user-visible mutable binding capability.
                    for _ in 0..3 {
                        self.reference(&index.0, &inner)?;
                    }
                    self.loop_depth += 1;
                    self.statements(body, &mut inner, in_function)?;
                    self.loop_depth -= 1;
                }
                StmtKind::Continue => {
                    if self.loop_depth == 0 {
                        return Err(BuildError::ContinueOutsideLoop);
                    }
                }
                StmtKind::LabeledLoop(label, body) | StmtKind::LabeledBlock(label, body) => {
                    self.owned(&label.0)?;
                    // A label is declared once in the whole module.
                    if !self.used_labels.insert(label.0.id) || self.bound.contains(&label.0.id) {
                        return Err(BuildError::DuplicateBinding(label.0.name.clone()));
                    }
                    let is_loop = matches!(statement.0, StmtKind::LabeledLoop(..));
                    self.labels.push((label.0.id, is_loop));
                    self.loop_depth += usize::from(is_loop);
                    self.statements(body, &mut visible.clone(), in_function)?;
                    self.loop_depth -= usize::from(is_loop);
                    self.labels.pop();
                }
                StmtKind::Break(label) | StmtKind::ContinueLabel(label) => {
                    self.owned(&label.0)?;
                    let need_loop = matches!(statement.0, StmtKind::ContinueLabel(..));
                    if !self
                        .labels
                        .iter()
                        .any(|&(id, is_loop)| id == label.0.id && (is_loop || !need_loop))
                    {
                        return Err(BuildError::UnknownLabel(label.0.name.clone()));
                    }
                }
                StmtKind::Const(symbol, expr) => {
                    self.expr(expr, visible)?;
                    self.bind(symbol, visible)?;
                }
                StmtKind::Function(symbol, params, body) => {
                    self.bind(symbol, visible)?;
                    let mut inner = visible.clone();
                    for param in params {
                        self.bind(param, &mut inner)?;
                    }
                    let outer_depth = self.loop_depth;
                    let outer_labels = std::mem::take(&mut self.labels);
                    self.loop_depth = 0;
                    self.statements(body, &mut inner, true)?;
                    self.loop_depth = outer_depth;
                    self.labels = outer_labels;
                }
                StmtKind::Block(body) => {
                    self.statements(body, &mut visible.clone(), in_function)?
                }
                StmtKind::If(test, yes, no) => {
                    self.expr(test, visible)?;
                    self.statements(yes, &mut visible.clone(), in_function)?;
                    if let Some(no) = no {
                        self.statements(no, &mut visible.clone(), in_function)?;
                    }
                }
                StmtKind::Return(expr) | StmtKind::ReturnUndefinedIf(expr) => {
                    if !in_function {
                        return Err(BuildError::ReturnOutsideFunction);
                    }
                    self.expr(expr, visible)?;
                }
                StmtKind::Throw(expr) | StmtKind::Expression(expr) => self.expr(expr, visible)?,
            }
        }
        Ok(())
    }
}

fn lower_label<'a>(label: &Label, ast: &AstBuilder<'a>) -> LabelIdentifier<'a> {
    LabelIdentifier::new(SPAN, Ident::from_str_in(&label.0.name, ast), ast)
}
fn lower_schema_path<'a>(
    object: &Symbol,
    path: &[SchemaField],
    ast: &AstBuilder<'a>,
) -> Expression<'a> {
    path.iter()
        .fold(lower_expr(&Expr::local(object), ast), |receiver, field| {
            Expression::new_computed_member_expression(
                SPAN,
                receiver,
                lower_expr(&Expr::string(&field.name), ast),
                false,
                ast,
            )
        })
}
fn lower_builtin_call<'a>(
    object: &'static str,
    method: &'static str,
    value: &Expr,
    ast: &AstBuilder<'a>,
) -> Expression<'a> {
    Expression::new_call_expression(
        SPAN,
        Expression::new_static_member_expression(
            SPAN,
            Expression::new_identifier(SPAN, object, ast),
            IdentifierName::new(SPAN, method, ast),
            false,
            ast,
        ),
        None,
        ArenaVec::from_array_in([Argument::from(lower_expr(value, ast))], ast),
        false,
        ast,
    )
}

fn method_call<'a, const N: usize>(
    receiver: &Symbol,
    method: &'static str,
    args: [Expr; N],
    ast: &AstBuilder<'a>,
) -> Expression<'a> {
    Expression::new_call_expression(
        SPAN,
        Expression::new_static_member_expression(
            SPAN,
            lower_expr(&Expr::local(receiver), ast),
            IdentifierName::new(SPAN, method, ast),
            false,
            ast,
        ),
        None,
        ArenaVec::from_array_in(args.map(|v| Argument::from(lower_expr(&v, ast))), ast),
        false,
        ast,
    )
}

fn lower_parameters<'a>(
    params: &[Symbol],
    kind: FormalParameterKind,
    ast: &AstBuilder<'a>,
) -> oxc::allocator::Box<'a, FormalParameters<'a>> {
    FormalParameters::boxed(
        SPAN,
        kind,
        ArenaVec::from_iter_in(
            params.iter().map(|s| {
                FormalParameter::new(
                    SPAN,
                    ArenaVec::new_in(ast),
                    BindingPattern::new_binding_identifier(
                        SPAN,
                        Ident::from_str_in(&s.name, ast),
                        ast,
                    ),
                    None,
                    None,
                    false,
                    None,
                    false,
                    false,
                    ast,
                )
            }),
            ast,
        ),
        None,
        ast,
    )
}

fn lower_array_repeat<'a>(
    params: &[Symbol; 2],
    args: &[Expr; 2],
    ast: &AstBuilder<'a>,
) -> Expression<'a> {
    let array = Expression::new_call_expression(
        SPAN,
        Expression::new_identifier(SPAN, "Array", ast),
        None,
        ArenaVec::from_array_in(
            [Argument::from(lower_expr(&Expr::local(&params[1]), ast))],
            ast,
        ),
        false,
        ast,
    );
    let fill = Expression::new_call_expression(
        SPAN,
        Expression::new_static_member_expression(
            SPAN,
            array,
            IdentifierName::new(SPAN, "fill", ast),
            false,
            ast,
        ),
        None,
        ArenaVec::from_array_in(
            [Argument::from(lower_expr(&Expr::local(&params[0]), ast))],
            ast,
        ),
        false,
        ast,
    );
    let mut builder = ArrowFunctionExpression::boxed(
        SPAN,
        false,
        None,
        lower_parameters(params, FormalParameterKind::ArrowFormalParameters, ast),
        None,
        ArrowFunctionBody::from(fill),
        ast,
    );
    // Oxc marks a parenthesized arrow in callee position as possibly invoked.
    builder.pife = true;
    Expression::new_call_expression(
        SPAN,
        Expression::ArrowFunctionExpression(builder),
        None,
        ArenaVec::from_iter_in(args.iter().map(|v| Argument::from(lower_expr(v, ast))), ast),
        false,
        ast,
    )
}

fn lower_expr<'a>(expr: &Expr, ast: &AstBuilder<'a>) -> Expression<'a> {
    match &expr.0 {
        ExprKind::NamedFunction(decl) => {
            let Statement::FunctionDeclaration(mut function) = lower_statement(decl, ast) else {
                unreachable!("named_function constructs a function declaration")
            };
            function.r#type = FunctionType::FunctionExpression;
            Expression::FunctionExpression(function)
        }
        ExprKind::Record(fields) => Expression::new_array_expression(
            SPAN,
            ArenaVec::from_iter_in(
                fields
                    .iter()
                    .map(|field| ArrayExpressionElement::from(lower_expr(field, ast))),
                ast,
            ),
            ast,
        ),
        ExprKind::RecordField(record, index) => Expression::new_computed_member_expression(
            SPAN,
            lower_expr(record, ast),
            Expression::new_numeric_literal(SPAN, *index as f64, None, ast),
            false,
            ast,
        ),
        ExprKind::SchemaPathRead(object, path) => lower_schema_path(object, path, ast),
        ExprKind::SchemaPathHasOwn(object, path, field) => Expression::new_call_expression(
            SPAN,
            Expression::new_static_member_expression(
                SPAN,
                Expression::new_identifier(SPAN, "Object", ast),
                IdentifierName::new(SPAN, "hasOwn", ast),
                false,
                ast,
            ),
            None,
            ArenaVec::from_array_in(
                [
                    Argument::from(lower_schema_path(object, path, ast)),
                    Argument::from(lower_expr(&Expr::string(&field.name), ast)),
                ],
                ast,
            ),
            false,
            ast,
        ),
        ExprKind::OwnEnumerableKeys(object) => {
            lower_builtin_call("Object", "keys", &Expr::local(object), ast)
        }
        ExprKind::NewMap { weak } => Expression::new_new_expression(
            SPAN,
            Expression::new_identifier(SPAN, if *weak { "WeakMap" } else { "Map" }, ast),
            None,
            ArenaVec::new_in(ast),
            ast,
        ),
        ExprKind::MapMember(receiver, member) => Expression::new_static_member_expression(
            SPAN,
            lower_expr(receiver, ast),
            IdentifierName::new(SPAN, *member, ast),
            false,
            ast,
        ),
        ExprKind::ArrayPop(array) => method_call(array, "pop", [], ast),
        ExprKind::ArrayRepeat(params, args) => lower_array_repeat(params, args, ast),
        ExprKind::ArrayPushOne(array, value) => Expression::new_call_expression(
            SPAN,
            Expression::new_static_member_expression(
                SPAN,
                lower_expr(&Expr::local(array), ast),
                IdentifierName::new(SPAN, "push", ast),
                false,
                ast,
            ),
            None,
            ArenaVec::from_array_in([Argument::from(lower_expr(value, ast))], ast),
            false,
            ast,
        ),
        ExprKind::IndexedRead(array, index) => Expression::new_computed_member_expression(
            SPAN,
            lower_expr(&Expr::local(array), ast),
            lower_expr(&Expr::local(index), ast),
            false,
            ast,
        ),
        ExprKind::SpliceOne(array, index) => Expression::new_call_expression(
            SPAN,
            Expression::new_static_member_expression(
                SPAN,
                lower_expr(&Expr::local(array), ast),
                IdentifierName::new(SPAN, "splice", ast),
                false,
                ast,
            ),
            None,
            ArenaVec::from_array_in(
                [
                    Argument::from(lower_expr(&Expr::local(index), ast)),
                    Argument::from(Expression::new_numeric_literal(SPAN, 1.0, None, ast)),
                ],
                ast,
            ),
            false,
            ast,
        ),
        ExprKind::IndexValue(index) => lower_expr(&Expr::local(&index.0), ast),
        ExprKind::Conditional(test, yes, no) => Expression::new_conditional_expression(
            SPAN,
            lower_expr(test, ast),
            lower_expr(yes, ast),
            lower_expr(no, ast),
            ast,
        ),
        ExprKind::TextIndexOf(text, pattern) => {
            method_call(text, "indexOf", [Expr::local(pattern)], ast)
        }
        ExprKind::TextBefore(text, position) => method_call(
            text,
            "slice",
            [Expr(ExprKind::Number(0)), Expr::local(position)],
            ast,
        ),
        ExprKind::TextAfter(text, position, pattern) => method_call(
            text,
            "slice",
            [Expr::binary(
                Binary::Add,
                Expr::local(position),
                Expr::byte_slice_length(pattern),
            )],
            ast,
        ),
        ExprKind::TextFirstUnit(text) => method_call(text, "charCodeAt", [Expr::i32(0)], ast),
        ExprKind::TextFirstPoint(text) => method_call(text, "codePointAt", [Expr::i32(0)], ast),
        ExprKind::TextScalarSlice(text, rest) => {
            // On empty input codePointAt(0) is undefined. Either slice of
            // the empty string is still empty.
            let width = Expr::conditional(
                Expr::binary(
                    Binary::Greater,
                    Expr(ExprKind::TextFirstPoint(text.clone())),
                    Expr::i32(0xffff),
                ),
                Expr::i32(2),
                Expr::i32(1),
            );
            if *rest {
                method_call(text, "slice", [width], ast)
            } else {
                method_call(text, "slice", [Expr::i32(0), width], ast)
            }
        }
        ExprKind::TextLastUnit(text) => Expression::new_computed_member_expression(
            SPAN,
            lower_expr(&Expr::local(text), ast),
            lower_expr(
                &Expr::binary(
                    Binary::Sub,
                    Expr::byte_slice_length(text),
                    Expr(ExprKind::Number(1)),
                ),
                ast,
            ),
            false,
            ast,
        ),
        ExprKind::TextCodeUnit(text, index) => {
            method_call(text, "charCodeAt", [Expr::index_value(index)], ast)
        }
        ExprKind::TextStartsWith(text, prefix) => {
            method_call(text, "startsWith", [Expr::local(prefix)], ast)
        }
        ExprKind::TextAfterPrefix(text, prefix) => {
            method_call(text, "slice", [Expr::byte_slice_length(prefix)], ast)
        }
        ExprKind::TextEndsWith(text, suffix) => {
            method_call(text, "endsWith", [Expr::local(suffix)], ast)
        }
        // slice(0,-0) is empty. Subtract lengths for the empty suffix too.
        ExprKind::TextBeforeSuffix(text, suffix) => method_call(
            text,
            "slice",
            [
                Expr(ExprKind::Number(0)),
                Expr::binary(
                    Binary::Sub,
                    Expr::byte_slice_length(text),
                    Expr::byte_slice_length(suffix),
                ),
            ],
            ast,
        ),
        ExprKind::StrAsBytes(text) => lower_str_as_bytes(text, ast),
        ExprKind::ByteSliceLength(slice) => Expression::new_static_member_expression(
            SPAN,
            lower_expr(&Expr::local(slice), ast),
            IdentifierName::new(SPAN, "length", ast),
            false,
            ast,
        ),
        ExprKind::IsNegativeZero(value) => Expression::new_call_expression(
            SPAN,
            Expression::new_static_member_expression(
                SPAN,
                Expression::new_identifier(SPAN, "Object", ast),
                IdentifierName::new(SPAN, "is", ast),
                false,
                ast,
            ),
            None,
            ArenaVec::from_array_in(
                [
                    Argument::from(lower_expr(value, ast)),
                    Argument::from(lower_expr(&Expr::negate(Expr::i32(0)), ast)),
                ],
                ast,
            ),
            false,
            ast,
        ),
        ExprKind::IsInteger(value) => lower_builtin_call("Number", "isInteger", value, ast),
        ExprKind::FloorDiv(left, right) => lower_builtin_call(
            "Math",
            "floor",
            &Expr::binary(Binary::Div, Expr::local(left), Expr::local(right)),
            ast,
        ),
        ExprKind::IsArray(value) => lower_builtin_call("Array", "isArray", value, ast),
        ExprKind::Object(fields) => Expression::new_object_expression(
            SPAN,
            ArenaVec::from_iter_in(
                fields.iter().map(|(name, value)| {
                    let key = Expression::new_string_literal(
                        SPAN,
                        oxc::str::JSStr::from_str_in(name, ast),
                        None,
                        ast,
                    );
                    ObjectPropertyKind::new_object_property(
                        SPAN,
                        PropertyKey::from(key),
                        lower_expr(value, ast),
                        false,
                        ast,
                    )
                }),
                ast,
            ),
            ast,
        ),
        ExprKind::Null => Expression::new_null_literal(SPAN, ast),
        ExprKind::Unit => Expression::new_unary_expression(
            SPAN,
            oxc::syntax::operator::UnaryOperator::Void,
            Expression::new_numeric_literal(SPAN, 0.0, None, ast),
            ast,
        ),
        ExprKind::FiniteMagnitude(n) => Expression::new_numeric_literal(SPAN, *n, None, ast),
        ExprKind::Number(n) => Expression::new_numeric_literal(SPAN, *n as f64, None, ast),
        ExprKind::BigInt(n) => Expression::new_big_int_literal(
            SPAN,
            oxc::str::Str::from_str_in(&n.to_string(), ast),
            None,
            ast,
        ),
        ExprKind::TypeofIs(value, expected) => Expression::new_binary_expression(
            SPAN,
            Expression::new_unary_expression(
                SPAN,
                UnaryOperator::Typeof,
                lower_expr(value, ast),
                ast,
            ),
            BinaryOperator::StrictEquality,
            lower_expr(&Expr::string(expected.spelling()), ast),
            ast,
        ),
        ExprKind::Logical(operator, left, right) => Expression::new_logical_expression(
            SPAN,
            lower_expr(left, ast),
            *operator,
            lower_expr(right, ast),
            ast,
        ),
        ExprKind::WellFormedText(value) => Expression::new_logical_expression(
            SPAN,
            lower_expr(&Expr::typeof_is(Expr::local(value), Typeof::String), ast),
            LogicalOperator::And,
            Expression::new_call_expression(
                SPAN,
                Expression::new_static_member_expression(
                    SPAN,
                    lower_expr(&Expr::local(value), ast),
                    IdentifierName::new(SPAN, "isWellFormed", ast),
                    false,
                    ast,
                ),
                None,
                ArenaVec::new_in(ast),
                false,
                ast,
            ),
            ast,
        ),
        ExprKind::Negate(value) => Expression::new_unary_expression(
            SPAN,
            UnaryOperator::UnaryNegation,
            lower_expr(value, ast),
            ast,
        ),
        ExprKind::LogicalNot(value) => Expression::new_unary_expression(
            SPAN,
            UnaryOperator::LogicalNot,
            lower_expr(value, ast),
            ast,
        ),
        ExprKind::BigIntFromUnsigned(value) => Expression::new_call_expression(
            SPAN,
            Expression::new_identifier(SPAN, "BigInt", ast),
            None,
            ArenaVec::from_array_in([Argument::from(lower_expr(&Expr::local(value), ast))], ast),
            false,
            ast,
        ),
        ExprKind::NumberFromBigInt(value) => Expression::new_call_expression(
            SPAN,
            Expression::new_identifier(SPAN, "Number", ast),
            None,
            ArenaVec::from_array_in([Argument::from(lower_expr(&Expr::local(value), ast))], ast),
            false,
            ast,
        ),
        ExprKind::Bool(b) => Expression::new_boolean_literal(SPAN, *b, ast),
        ExprKind::String(s) => {
            Expression::new_string_literal(SPAN, oxc::str::JSStr::from_str_in(s, ast), None, ast)
        }
        ExprKind::Local(s) => {
            Expression::new_identifier(SPAN, Ident::from_str_in(&s.name, ast), ast)
        }
        ExprKind::Binary(op, left, right) => Expression::new_binary_expression(
            SPAN,
            lower_expr(left, ast),
            match op {
                Binary::Add => BinaryOperator::Addition,
                Binary::Sub => BinaryOperator::Subtraction,
                Binary::Mul => BinaryOperator::Multiplication,
                Binary::Div => BinaryOperator::Division,
                Binary::Rem => BinaryOperator::Remainder,
                Binary::BitAnd => BinaryOperator::BitwiseAnd,
                Binary::BitOr => BinaryOperator::BitwiseOR,
                Binary::BitXor => BinaryOperator::BitwiseXOR,
                Binary::ShiftLeft => BinaryOperator::ShiftLeft,
                Binary::ShiftRight => BinaryOperator::ShiftRight,
                Binary::ShiftRightUnsigned => BinaryOperator::ShiftRightZeroFill,
                Binary::Equal => BinaryOperator::StrictEquality,
                Binary::NotEqual => BinaryOperator::StrictInequality,
                Binary::Less => BinaryOperator::LessThan,
                Binary::LessEqual => BinaryOperator::LessEqualThan,
                Binary::Greater => BinaryOperator::GreaterThan,
                Binary::GreaterEqual => BinaryOperator::GreaterEqualThan,
            },
            lower_expr(right, ast),
            ast,
        ),
        ExprKind::Call(callee, args) => Expression::new_call_expression(
            SPAN,
            lower_expr(callee, ast),
            None,
            ArenaVec::from_iter_in(
                args.iter().map(|arg| Argument::from(lower_expr(arg, ast))),
                ast,
            ),
            false,
            ast,
        ),
    }
}
fn lower_statements<'a>(body: &[Stmt], ast: &AstBuilder<'a>) -> ArenaVec<'a, Statement<'a>> {
    let mut statements = ArenaVec::new_in(ast);
    for stmt in body {
        match &stmt.0 {
            StmtKind::FunctionGroup(functions) => {
                for function in functions {
                    statements.push(lower_statement(function, ast));
                }
            }
            StmtKind::CheckedIndex(index, source, upper_bound, form) => {
                statements.extend(lower_statements(
                    &checked_index_statements(index, source.clone(), *upper_bound, *form),
                    ast,
                ));
            }
            StmtKind::CheckedByteIndex(index, slice, source) => {
                statements.extend(lower_statements(
                    &checked_byte_index_statements(index, slice, source.clone()),
                    ast,
                ));
            }
            StmtKind::CheckedWireArray(destination, array, index, operation, length) => {
                statements.extend(lower_statements(
                    &checked_wire_array_statements(destination, array, index, *operation, length),
                    ast,
                ));
            }
            _ => statements.push(lower_statement(stmt, ast)),
        }
    }
    statements
}
fn lower_statement<'a>(stmt: &Stmt, ast: &AstBuilder<'a>) -> Statement<'a> {
    match &stmt.0 {
        StmtKind::FunctionGroup(_)
        | StmtKind::CheckedIndex(..)
        | StmtKind::CheckedByteIndex(..)
        | StmtKind::CheckedWireArray(..) => {
            unreachable!("statement expansions are flattened before lowering")
        }
        StmtKind::CheckUnsigned(value, admission) => lower_check_unsigned(value, *admission, ast),
        StmtKind::CheckUsizeBigInt(value) => lower_check_usize_bigint(value, ast),
        StmtKind::CheckU64(value) => lower_check_u64(value, ast),
        StmtKind::CheckBorrowedText(value) => lower_check_borrowed_text(value, ast),
        StmtKind::CheckI32(value) => lower_check_i32(value, ast),
        StmtKind::CheckBool(value) => {
            lower_check_primitive(value, "boolean", "Expected a Rust bool", ast)
        }
        StmtKind::CheckF64(value) => {
            lower_check_primitive(value, "number", "Expected a Rust f64", ast)
        }
        StmtKind::InvalidRustValue => boundary_error("TypeError", "Invalid Rust value", ast),
        StmtKind::CheckByteSlice(value) => lower_check_byte_slice(value, ast),
        StmtKind::ArrayCapacityPanic => Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                oxc::syntax::operator::AssignmentOperator::Assign,
                AssignmentTarget::new_static_member_expression(
                    SPAN,
                    lower_expr(&Expr::record(vec![]), ast),
                    IdentifierName::new(SPAN, "length", ast),
                    false,
                    ast,
                ),
                Expression::new_numeric_literal(SPAN, f64::from(u32::MAX) + 1.0, None, ast),
                ast,
            ),
            ast,
        ),
        StmtKind::RustPanic => Statement::new_throw_statement(
            SPAN,
            Expression::new_new_expression(
                SPAN,
                Expression::new_identifier(SPAN, "Error", ast),
                None,
                ArenaVec::from_array_in(
                    [Argument::from(Expression::new_string_literal(
                        SPAN,
                        "Rust panic",
                        None,
                        ast,
                    ))],
                    ast,
                ),
                ast,
            ),
            ast,
        ),
        StmtKind::Assign(symbol, operator, expr) => Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                *operator,
                AssignmentTarget::new_assignment_target_identifier(
                    SPAN,
                    Ident::from_str_in(&symbol.name, ast),
                    ast,
                ),
                lower_expr(expr, ast),
                ast,
            ),
            ast,
        ),
        StmtKind::IndexedWrite(array, index, value) => Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                oxc::syntax::operator::AssignmentOperator::Assign,
                AssignmentTarget::new_computed_member_expression(
                    SPAN,
                    lower_expr(&Expr::local(array), ast),
                    lower_expr(&Expr::local(&index.0), ast),
                    false,
                    ast,
                ),
                lower_expr(value, ast),
                ast,
            ),
            ast,
        ),
        StmtKind::SchemaFieldWrite(record, field, value) => Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                oxc::syntax::operator::AssignmentOperator::Assign,
                AssignmentTarget::new_computed_member_expression(
                    SPAN,
                    lower_expr(&Expr::local(record), ast),
                    lower_expr(&Expr::string(field.label()), ast),
                    false,
                    ast,
                ),
                lower_expr(value, ast),
                ast,
            ),
            ast,
        ),
        StmtKind::RecordWrite(record, index, value) => Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                oxc::syntax::operator::AssignmentOperator::Assign,
                AssignmentTarget::new_computed_member_expression(
                    SPAN,
                    lower_expr(&Expr::local(record), ast),
                    Expression::new_numeric_literal(SPAN, *index as f64, None, ast),
                    false,
                    ast,
                ),
                lower_expr(value, ast),
                ast,
            ),
            ast,
        ),
        StmtKind::While(test, body) => Statement::new_while_statement(
            SPAN,
            lower_expr(test, ast),
            Statement::new_block_statement(SPAN, lower_statements(body, ast), ast),
            ast,
        ),
        StmtKind::ForEachIndex(length, index, body) => {
            let Statement::VariableDeclaration(initial) = lower_statement(
                &Stmt::mutable(&index.0, Expr::number(0).expect("exact zero")),
                ast,
            ) else {
                unreachable!("controlled index initializer")
            };
            let Statement::ExpressionStatement(update) = lower_statement(
                &Stmt::assign(
                    &index.0,
                    Expr::binary(
                        Binary::Add,
                        Expr::local(&index.0),
                        Expr::number(1).expect("exact one"),
                    ),
                ),
                ast,
            ) else {
                unreachable!("controlled index update")
            };
            Statement::new_for_statement(
                SPAN,
                Some(ForStatementInit::VariableDeclaration(initial)),
                Some(lower_expr(
                    &Expr::binary(Binary::Less, Expr::local(&index.0), length.clone()),
                    ast,
                )),
                Some(update.unbox().expression),
                Statement::new_block_statement(SPAN, lower_statements(body, ast), ast),
                ast,
            )
        }
        StmtKind::Continue => Statement::new_continue_statement(SPAN, None, ast),
        StmtKind::LabeledLoop(label, body) => Statement::new_labeled_statement(
            SPAN,
            lower_label(label, ast),
            Statement::new_while_statement(
                SPAN,
                lower_expr(&Expr::boolean(true), ast),
                Statement::new_block_statement(SPAN, lower_statements(body, ast), ast),
                ast,
            ),
            ast,
        ),
        StmtKind::LabeledBlock(label, body) => Statement::new_labeled_statement(
            SPAN,
            lower_label(label, ast),
            Statement::new_block_statement(SPAN, lower_statements(body, ast), ast),
            ast,
        ),
        StmtKind::Break(label) => {
            Statement::new_break_statement(SPAN, Some(lower_label(label, ast)), ast)
        }
        StmtKind::ContinueLabel(label) => {
            Statement::new_continue_statement(SPAN, Some(lower_label(label, ast)), ast)
        }
        StmtKind::Const(symbol, expr) | StmtKind::Mutable(symbol, expr) => {
            Statement::new_variable_declaration(
                SPAN,
                if matches!(stmt.0, StmtKind::Mutable(..)) {
                    VariableDeclarationKind::Let
                } else {
                    VariableDeclarationKind::Const
                },
                ArenaVec::from_array_in(
                    [VariableDeclarator::new(
                        SPAN,
                        BindingPattern::new_binding_identifier(
                            SPAN,
                            Ident::from_str_in(&symbol.name, ast),
                            ast,
                        ),
                        None,
                        Some(lower_expr(expr, ast)),
                        false,
                        ast,
                    )],
                    ast,
                ),
                false,
                ast,
            )
        }
        StmtKind::Function(symbol, params, body) => Statement::new_function_declaration(
            SPAN,
            FunctionType::FunctionDeclaration,
            Some(BindingIdentifier::new(
                SPAN,
                Ident::from_str_in(&symbol.name, ast),
                ast,
            )),
            false,
            false,
            false,
            None,
            None,
            lower_parameters(params, FormalParameterKind::FormalParameter, ast),
            None,
            Some(FunctionBody::boxed(
                SPAN,
                ArenaVec::new_in(ast),
                lower_statements(body, ast),
                ast,
            )),
            ast,
        ),
        StmtKind::Block(body) => {
            Statement::new_block_statement(SPAN, lower_statements(body, ast), ast)
        }
        StmtKind::If(test, yes, no) => Statement::new_if_statement(
            SPAN,
            lower_expr(test, ast),
            Statement::new_block_statement(SPAN, lower_statements(yes, ast), ast),
            no.as_ref()
                .map(|no| Statement::new_block_statement(SPAN, lower_statements(no, ast), ast)),
            ast,
        ),
        StmtKind::ReturnUndefinedIf(test) => Statement::new_if_statement(
            SPAN,
            lower_expr(test, ast),
            Statement::new_return_statement(SPAN, Some(lower_expr(&Expr::unit(), ast)), ast),
            None,
            ast,
        ),
        StmtKind::Return(expr) => {
            Statement::new_return_statement(SPAN, Some(lower_expr(expr, ast)), ast)
        }
        StmtKind::Throw(expr) => Statement::new_throw_statement(SPAN, lower_expr(expr, ast), ast),
        StmtKind::Expression(expr) => {
            let expression = lower_expr(expr, ast);
            // A bare string at the start of a body reparses as a directive.
            // The builder represents an expression statement with a discarded result.
            let expression = if matches!(expression, Expression::StringLiteral(_)) {
                Expression::new_unary_expression(SPAN, UnaryOperator::Void, expression, ast)
            } else {
                expression
            };
            Statement::new_expression_statement(SPAN, expression, ast)
        }
    }
}

// These fixed intrinsics expose no arbitrary property/global/constructor API.
fn boundary_error<'a>(
    constructor: &'static str,
    message: &'static str,
    ast: &AstBuilder<'a>,
) -> Statement<'a> {
    Statement::new_throw_statement(
        SPAN,
        Expression::new_new_expression(
            SPAN,
            Expression::new_identifier(SPAN, constructor, ast),
            None,
            ArenaVec::from_array_in(
                [Argument::from(Expression::new_string_literal(
                    SPAN, message, None, ast,
                ))],
                ast,
            ),
            ast,
        ),
        ast,
    )
}
fn lower_check_byte_slice<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Statement<'a> {
    let instance = Expression::new_binary_expression(
        SPAN,
        lower_expr(&Expr::local(value), ast),
        BinaryOperator::Instanceof,
        Expression::new_identifier(SPAN, "Uint8Array", ast),
        ast,
    );
    let invalid = Expression::new_logical_expression(
        SPAN,
        Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, instance, ast),
        oxc::syntax::operator::LogicalOperator::Or,
        Expression::new_binary_expression(
            SPAN,
            lower_expr(&Expr::byte_slice_length(value), ast),
            BinaryOperator::GreaterThan,
            Expression::new_numeric_literal(SPAN, f64::from(u32::MAX), None, ast),
            ast,
        ),
        ast,
    );
    Statement::new_if_statement(
        SPAN,
        invalid,
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [boundary_error(
                    "TypeError",
                    "Expected a Rust byte slice",
                    ast,
                )],
                ast,
            ),
            ast,
        ),
        None,
        ast,
    )
}
fn lower_str_as_bytes<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Expression<'a> {
    let encoder = Expression::new_new_expression(
        SPAN,
        Expression::new_identifier(SPAN, "TextEncoder", ast),
        None,
        ArenaVec::new_in(ast),
        ast,
    );
    Expression::new_call_expression(
        SPAN,
        Expression::new_static_member_expression(
            SPAN,
            encoder,
            IdentifierName::new(SPAN, "encode", ast),
            false,
            ast,
        ),
        None,
        ArenaVec::from_array_in([Argument::from(lower_expr(&Expr::local(value), ast))], ast),
        false,
        ast,
    )
}
fn lower_check_borrowed_text<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Statement<'a> {
    use oxc::syntax::operator::LogicalOperator::{And, Or};

    let local = || lower_expr(&Expr::local(value), ast);
    let member = |base, key| {
        Expression::new_static_member_expression(
            SPAN,
            base,
            IdentifierName::new(SPAN, key, ast),
            false,
            ast,
        )
    };
    let not_string = Expression::new_binary_expression(
        SPAN,
        Expression::new_unary_expression(SPAN, UnaryOperator::Typeof, local(), ast),
        BinaryOperator::StrictInequality,
        lower_expr(&Expr::string("string"), ast),
        ast,
    );
    let well_formed = Expression::new_call_expression(
        SPAN,
        member(local(), "isWellFormed"),
        None,
        ArenaVec::new_in(ast),
        false,
        ast,
    );
    let malformed =
        Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, well_formed, ast);
    // At most three UTF-8 bytes per UTF-16 code unit in well-formed text.
    // Ordinary arguments need no allocation to check the bound.
    let exceeds = |length, max: u32| {
        Expression::new_binary_expression(
            SPAN,
            length,
            BinaryOperator::GreaterThan,
            Expression::new_numeric_literal(SPAN, f64::from(max), None, ast),
            ast,
        )
    };
    let needs_byte_count = exceeds(member(local(), "length"), u32::MAX / 3);
    let bytes = lower_str_as_bytes(value, ast);
    let oversized = Expression::new_logical_expression(
        SPAN,
        needs_byte_count,
        And,
        exceeds(member(bytes, "length"), u32::MAX),
        ast,
    );
    let invalid = Expression::new_logical_expression(
        SPAN,
        Expression::new_logical_expression(SPAN, not_string, Or, malformed, ast),
        Or,
        oversized,
        ast,
    );
    Statement::new_if_statement(
        SPAN,
        invalid,
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [boundary_error(
                    "TypeError",
                    "Expected a Rust string slice",
                    ast,
                )],
                ast,
            ),
            ast,
        ),
        None,
        ast,
    )
}
fn lower_check_i32<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Statement<'a> {
    let local = || Expr::local(value);
    // Short circuit before any coercing relational operation.
    let invalid = Expr::logical_or(
        Expr::logical_or(
            Expr::logical_not(Expr::is_integer(local())),
            Expr::binary(Binary::Less, local(), Expr::i32(i32::MIN)),
        ),
        Expr::binary(Binary::Greater, local(), Expr::i32(i32::MAX)),
    );
    let negative_zero = lower_expr(&Expr::is_negative_zero(local()), ast);
    Statement::new_if_statement(
        SPAN,
        Expression::new_logical_expression(
            SPAN,
            lower_expr(&invalid, ast),
            LogicalOperator::Or,
            negative_zero,
            ast,
        ),
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [boundary_error("RangeError", "Expected a Rust i32", ast)],
                ast,
            ),
            ast,
        ),
        None,
        ast,
    )
}
fn wrong_primitive<'a>(value: &Symbol, tag: &'static str, ast: &AstBuilder<'a>) -> Expression<'a> {
    Expression::new_binary_expression(
        SPAN,
        Expression::new_unary_expression(
            SPAN,
            oxc::syntax::operator::UnaryOperator::Typeof,
            lower_expr(&Expr::local(value), ast),
            ast,
        ),
        BinaryOperator::StrictInequality,
        lower_expr(&Expr::string(tag), ast),
        ast,
    )
}

// Keep the typeof test first. Out-of-domain values, including objects with
// hostile coercions, must fail before either comparison is evaluated.
fn lower_check_u64<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Statement<'a> {
    let mut invalid = wrong_primitive(value, "bigint", ast);
    for (op, bound) in [(Binary::Less, 0), (Binary::Greater, u64::MAX)] {
        let test = Expr::binary(op, Expr::local(value), Expr::bigint(u128::from(bound)));
        invalid = Expression::new_logical_expression(
            SPAN,
            invalid,
            LogicalOperator::Or,
            lower_expr(&test, ast),
            ast,
        );
    }
    Statement::new_if_statement(
        SPAN,
        invalid,
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [boundary_error("RangeError", "Expected a Rust u64", ast)],
                ast,
            ),
            ast,
        ),
        None,
        ast,
    )
}

fn lower_check_primitive<'a>(
    value: &Symbol,
    tag: &'static str,
    message: &'static str,
    ast: &AstBuilder<'a>,
) -> Statement<'a> {
    let condition = wrong_primitive(value, tag, ast);
    Statement::new_if_statement(
        SPAN,
        condition,
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in([boundary_error("TypeError", message, ast)], ast),
            ast,
        ),
        None,
        ast,
    )
}
fn lower_check_unsigned<'a>(
    value: &Symbol,
    admission: NumberAdmission,
    ast: &AstBuilder<'a>,
) -> Statement<'a> {
    let member = Expression::new_static_member_expression(
        SPAN,
        Expression::new_identifier(SPAN, "Number", ast),
        IdentifierName::new(SPAN, "isInteger", ast),
        false,
        ast,
    );
    let call = Expression::new_call_expression(
        SPAN,
        member,
        None,
        ArenaVec::from_array_in([Argument::from(lower_expr(&Expr::local(value), ast))], ast),
        false,
        ast,
    );
    let range = |op, n| {
        Statement::new_if_statement(
            SPAN,
            lower_expr(
                &Expr::binary(
                    op,
                    Expr::local(value),
                    Expr::number(n).expect("exact unsigned Number bound"),
                ),
                ast,
            ),
            Statement::new_block_statement(
                SPAN,
                ArenaVec::from_array_in(
                    [boundary_error("RangeError", admission.message(), ast)],
                    ast,
                ),
                ast,
            ),
            None,
            ast,
        )
    };
    Statement::new_if_statement(
        SPAN,
        call,
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [
                    range(Binary::Less, 0),
                    range(Binary::Greater, admission.maximum()),
                ],
                ast,
            ),
            ast,
        ),
        Some(Statement::new_block_statement(
            SPAN,
            ArenaVec::from_array_in(
                [boundary_error("RangeError", admission.message(), ast)],
                ast,
            ),
            ast,
        )),
        ast,
    )
}

fn lower_check_usize_bigint<'a>(value: &Symbol, ast: &AstBuilder<'a>) -> Statement<'a> {
    let conditions = [
        Expr::binary(Binary::Equal, Expr::is_bigint(value), Expr::boolean(false)),
        Expr::binary(Binary::Less, Expr::local(value), Expr::bigint(0)),
        Expr::binary(
            Binary::Greater,
            Expr::local(value),
            Expr::bigint(u128::from(u64::MAX)),
        ),
    ];
    Statement::new_block_statement(
        SPAN,
        ArenaVec::from_iter_in(
            conditions.iter().map(|condition| {
                Statement::new_if_statement(
                    SPAN,
                    lower_expr(condition, ast),
                    Statement::new_block_statement(
                        SPAN,
                        ArenaVec::from_array_in(
                            [boundary_error("RangeError", "Expected a Rust usize", ast)],
                            ast,
                        ),
                        ast,
                    ),
                    None,
                    ast,
                )
            }),
            ast,
        ),
        ast,
    )
}
