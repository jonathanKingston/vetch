# Restricted Oxc builders (shared backend PRs 1–2)

This standalone crate pins `oxc = "=0.164.0"` with codegen/semantic features,
default features disabled, and a separate Cargo.lock. Transitive feature
requirements still apply. Rust nightly-2026-11-25 satisfies Oxc's Rust 1.98
minimum. No dependencies or lockfiles changed in PR 2.

The PR 5 opt-in LLBC scalar path uses this crate through backend-js. Default
compiler output remains unchanged. The existing lint/verification
entry points already discover this crate's tests.

## Public construction API

`ModuleBuilder` allocates module-owned `Symbol` handles. `Expr` and `Stmt` have
private representations; callers cannot inject Oxc nodes or raw source. PR 1's
Oxc reexports and raw AST analysis/generation functions are now private. Its five
low-level integration tests are retained as internal tests.

```rust
use js_tooling::{Binary, Expr, ModuleBuilder, Stmt};

let mut module = ModuleBuilder::new();
let function = module.symbol("calculate")?;
let parameter = module.symbol("value")?;
let result = module.finish(
    vec![Stmt::function(&function, vec![parameter.clone()], vec![
        Stmt::return_(Expr::binary(
            Binary::Add, Expr::local(&parameter), Expr::number(1)?,
        )),
    ])],
    vec![("calculate".into(), function)],
)?;
// result.source() contains the generated ES module.
# Ok::<(), js_tooling::BuildError>(())
```

Supported syntax:

- Exact nonnegative Number literals through `2^53−1`, unsigned BigInt literals
  through `2^128−1`, Booleans and strings.
- Symbol references, calls, arithmetic and strict equality/order comparisons.
- Const declarations, named ordinary functions, blocks, if/else, return, throw,
  expression statements, and named exports of top-level bindings.

Names use a deliberately conservative ASCII identifier policy. Empty, malformed,
reserved/strict-binding names reject. Generated local names include an allocated
ID, so equal hints never shadow or capture each other. Export names are separately
validated aliases; they do not create lexical bindings. String input is always
literal data and Oxc handles escaping.

No raw AST/source constructor, snippets, arbitrary global references,
member access, assignments, loops, async/generators or eval construct is exposed.
`ModuleBuilder::import(specifier, name, hint)` is the only import form: one named
binding from a relative `./`/`../` `.mjs`/`.js` path of plain ASCII segments,
bound to a fresh hygienic local before the body. Bare packages, URLs, queries,
quotes and repeated (specifier, name) pairs refuse. Imported bindings count in
the scope report like any other module binding. Generated functions
may receive callbacks as parameters; this API is not a hostile-code sandbox.
`Binary` operations are JavaScript operations, **not checked Rust arithmetic**.
Typed Core IR and overflow semantics belong to later PRs.

## Validation and hygiene contract

`finish` consumes the module builder and validates the complete construction tree:

1. Every symbol belongs to this builder (private owner identity plus local ID).
2. Every symbol binds at most once, including parameters and disjoint scopes.
3. Every reference names a visible binding. Const initializers run before their
   new binding becomes visible. Blocks/branches/functions cannot leak bindings.
4. Declarations are admitted in order. Function self-recursion is supported;
   forward references and later-declaration captures conservatively reject even
   where JavaScript hoisting might allow them. Earlier outer bindings can be
   captured by nested functions.
5. Return occurs inside a function; exports name visible top-level bindings and
   have unique valid external names.
6. After lowering to Oxc AST, codegen must reparse to the same syntax tree
   ignoring source locations and redundant parentheses. Scope analysis must find no
   unresolved names except the fixed builtin globals required by selected closed
   panic/admission intrinsics. These accept no source or caller-selected global
   name. Parsed binding names and per-binding reference counts must
   match the validator's expected map, with no duplicate generated binding names.

The name supply is deterministic for the same allocation order; private owner
identity never enters output. Source ranges in `GeneratedModule::scopes()` refer
to emitted UTF-8 bytes. No Oxc arenas or mutable syntax escape.

`analyse_module(source)` remains public for **diagnostics only**: it reports
bindings/unresolved names and refuses all parser/semantic syntax diagnostics. It
cannot turn source into `Expr`, `Stmt`, or `GeneratedModule`.

## Structural record predicates

`RecordSchema::predicate` builds the ordered JavaScript admission predicate for an
object with required own fields. Schemas use module-owned `SchemaField` labels and
support nested records, booleans, u32, ordered finite enum tags, nullable value
wrappers, arrays, and well-formed UTF-16 strings. Predicates short-circuit in
field order. A u32 leaf reads its path for `Number.isInteger`, the lower bound
and the upper bound. The bounds retain ordinary JavaScript relational behavior
when successive getters return different values.

Array and text builders return a unary helper statement to place before the
predicate that uses it. The predicate reads the helper argument once. The
array helper checks `Array.isArray` and uses an ordinary length read at each
loop test and one item lookup per visited index. A present option wrapper
follows the legacy `typeof`, array and own-property checks after its null
alternative.

`Stmt::check_rust_value(schema.predicate(&root))` evaluates that predicate once
and throws `TypeError("Invalid Rust value")` when it returns false. Getter
exceptions propagate unchanged. A successful guard retains the original
root, and later property reads remain ordinary observations.

The external unmount fixture assembles a structural guard, two independent
field observations, a checked in-place removal, and a checked import call. It
tests the generated Oxc module with hostile getters, proxies and ordinary
JavaScript length comparisons. Frontend admission and Core external references
are separate integration work. The opt-in test uses Node's EventTarget and
loads the frozen checked DOM module via `FROZEN_CHECKED_DOM_MODULE`.

## Tests

```sh
cargo fmt --manifest-path crates/js-tooling/Cargo.toml --all --check
cargo test --locked --manifest-path crates/js-tooling/Cargo.toml --target-dir target/lint
cargo clippy --locked --manifest-path crates/js-tooling/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
```

Tests cover repeated hints and nested captures, foreign symbols with identical
printed names, duplicate bindings/parameters/exports, lexical escape, forward and
self-initializer refusal, invalid/reserved names, exact numeric limits, literal
injection, deterministic generation, every binary operator, calls, branches,
blocks, recursion, throws and effect/error order. Public-API tests load the actual
ES modules in Node through data URLs; PR 1's V8 syntax check is retained. Compile-
fail doctests check that raw expressions, low-level Oxc generation/types and
forged symbols are unavailable. Test fixture/harness JS is not emitted runtime code.

## Proof boundary and next obligations

This PR states invariants and checks them in Rust; it adds **no Lean theorem**.
The remaining general obligations are name-supply injectivity, validator soundness
for lexical scope/initialization, and binder/reference-preserving lowering to the
actual Oxc AST. The syntax-tree check catches changes to operators, literals, and
statement order that can pass a binding-name or count comparison.

Oxc AST, semantic analysis, printer/parser and native JS execution remain trusted.
Same-tool printing/reparsing is not an independent proof. Tests exercise Node's
independent parser/engine but cannot establish universal semantic preservation.
No existing Lean guarantee is broadened. Host capabilities, Rust type/range/effect
preservation, checked arithmetic and source/minifier bridges remain separate work.

PR 6 adds closed `Stmt::check_u32` / `Stmt::check_bool` intrinsics. They require a
visible owned symbol and construct fixed admission ASTs. Scope checking admits
only the exact builtin globals used by the selected intrinsics (`Number`,
`RangeError`, `TypeError`, and the existing panic `Error`). They expose no general
global/member/constructor API. Complete-module tests exercise hostile inputs,
missing/extra arguments, native exceptions and signed zero.

`Expr::unit()` adds one closed literal form: an Oxc unary `void` applied to the
numeric zero literal. It admits no caller-selected operator or operand and adds
no global capability. Parser, scope and native execution tests check its output.

## Pure function-declaration groups

`Stmt::function_group(Vec<Stmt>)` permits only function declarations. Their names
are bound together before their bodies are checked. Bodies can capture values
initialized before the group and refer to other group members. A group introduces
no runtime statements or extra lexical block; Oxc prints flat declarations.

Non-function members, duplicate/foreign symbols, escaping group bindings and
references to later constants refuse. Ordinary declaration order is unchanged.
In particular, a constant initializer cannot call a later group whose body would
read that uninitialized constant. This supplies mutual recursion without broadly
relaxing the existing initialization checks. Model-to-native scope preservation
remains an open proof obligation.


## Record construction

`Expr::record` builds a dense array with no holes/spreads. `record_field` admits
only an exact constant ordinal; callers cannot supply a property expression or
read a constructor/prototype by name. `Expr::object` builds computed string-key
properties from data labels and rejects duplicates. Oxc handles string escaping;
`__proto__` remains an own data property rather than prototype-setter syntax.
All value/base expressions receive the existing owner, scope and initialization
checks. These are construction forms, not raw-source or arbitrary-global escapes.


## Exact unsigned BigInt literals

`Expr::bigint(u128)` constructs an Oxc `BigIntLiteral` from canonical unsigned
decimal data with no raw spelling. It accepts no source text, introduces no
global `BigInt` lookup, and preserves all 128 input bits. This covers the 64-bit
usize maximum and the `2^64` modulus required by the next arithmetic backend
stage. `Expr::number` still refuses values above `2^53-1`; it never rounds or
changes representation implicitly. Existing generated modules use no new form.

Tests compare boundary literals through `2^128-1` with independent powers of
two in Node, check parser/scope/codegen integration and deterministic
printing, and retain foreign-symbol and raw-source refusals. Existing `Binary`
operators retain JavaScript semantics: mixed Number/BigInt arithmetic throws;
this syntax API does not establish Rust widths, overflow or cast behavior.

This foundation does not yet admit usize in the shared backend or either source
frontend. No new Lean preservation claim is made: the Rust decimal formatter,
Oxc BigInt AST/printer/parser and native BigInt execution bridge remain open.
Width-directed lowering and its arithmetic model/representation obligations are
the following stage; Core's exact unsigned reference semantics already exist.

## Checked numeric-index tokens

`ModuleBuilder::numeric_index(hint)` mints an opaque owned `NumericIndex`. It has
no unchecked constructor or Symbol getter. `Stmt::checked_index(&token, source,
upper_bound: u32)` evaluates source once and binds the token in the current scope.
Primitive BigInts are checked against zero and the exact exclusive BigInt bound
before Number conversion. Other inputs must pass the closed noncoercing native
`Number.isInteger` predicate and the same full-value numeric bounds. Invalid
strings (including constructor/prototype spellings), objects, Symbols, fractions,
NaN/infinities, negatives and out-of-bounds values throw the fixed Rust panic.
There is no truncation/modulo normalization that could turn invalid values valid.
An empty bound rejects every index. Successful Number `-0` is retained; a valid
BigInt is converted only after its value is known to lie below the u32 bound.

`Expr::indexed_read(&array_symbol, &token)` and
`Stmt::indexed_write(&array_symbol, &token, value)` accept only that token as a
dynamic key. `Expr::index_value(&token)` can read its normalized primitive value
without exposing the binding. Property writes do not rebind const array locals.
The internal check expansion is shared by lexical validation and AST lowering;
foreign, unbound, duplicate and escaping-branch tokens refuse. Existing output
allocates no new symbols/globals or statements when these forms are unused.

This is a restricted syntax/bounds foundation, not array/source admission. The
caller still supplies target shape, actual-length and Core type/effect facts;
the token proves a check against its chosen exact constant, not that the target
has that length. No public array ABI, arbitrary dynamic-expression member key,
raw-source constructor or arbitrary named-property API is introduced.

Tests cover token privacy/ownership/scopes, native rejection before target
access/coercion, huge signed/unsigned BigInts before instrumented Number conversion,
empty/maximum bounds, signed zero, exactly-once source/RHS evaluation, throw order,
property writes through const bindings and unchanged unused output. The complete
js-tooling suite passed: five unit tests, 27 existing builder tests, four new index
test groups with Node execution, one runnable doctest and eight compile-fail
doctests. Strict all-target clippy with warnings denied also passed. No compiler,
Core, source frontend or public array ABI was widened by these checks.

Existing `CoreScalar.bounded_success` describes preservation of an admitted Nat
index and its bound; `CoreScalar.first_error` describes skipping a continuation
after failure. Those abstract laws apply only after primitive/integer/nonnegative
admission. They do not prove that this builder's check, native BigInt/Number
conversion, lexical expansion, Oxc AST/printing or JavaScript effects implement
the models. Those preservation bridges remain open; passing tests will not
complete Rust-to-JavaScript verification.

## Literal schema-field observations

`Expr::null()` is a closed null literal, distinct from `Expr::unit()` (`void 0`).
`Expr::is_null(&symbol)` uses strict equality, never truthiness or coercion.
A trusted caller explicitly registers a constant label with
`ModuleBuilder::admit_schema_field(label)` and passes its opaque module-owned
`SchemaField` to `Expr::schema_field_read(&symbol, &field)`. The receiver must be
visible and owned; a label minted by another module refuses. Labels are string
literal data, including escaped names, never dynamic key expressions or source.

A read performs exactly one ordinary property observation. It does not check
own-property membership, schema validity, receiver shape or field type; nor does
it copy, coerce, freeze or normalize. Getters, proxies, inherited properties and
original exceptions remain observable. Labels are caller assertions, not proof
certificates. Capturing a child in a const retains that child's identity even if
a later source operation replaces the parent's property.

This narrow exception to the older member-access restriction introduces no
arbitrary dynamic key, raw AST/source escape, setter, Core type, HostCapability,
wire codec or source admission. The syntax-only `partial-wire-observation`
example can observe null/value/version through an explicitly selected real
checked boundary import. Its fixture is a partial observation, not Snapshot
restoration, typed host lowering or TodoMVC parity. Caller/schema/effect and
Oxc/printing/native-JavaScript preservation bridges remain open.
