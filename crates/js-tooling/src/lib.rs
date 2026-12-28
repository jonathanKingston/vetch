//! Pinned Oxc integration for the shared JavaScript backend.
//!
//! Rust typing and ownership checks happen before generation. The restricted
//! builder constructs ASTs. Separate runtime templates go through the same
//! syntax checks, scope analysis, printer and syntax tree comparison.

use std::{fmt, ops::Range};

#[cfg(test)]
use oxc::allocator;
#[cfg(test)]
use oxc::{ast, span, syntax};

mod builders;
mod record_guard;
pub use builders::{
    ArrayLength, Binary, BuildError, Expr, GeneratedModule, Label, MAX_SAFE_INTEGER, ModuleBuilder,
    NumericIndex, SchemaField, Stmt, Symbol, Typeof, validate_binding_name, validate_export_name,
};
use oxc::{
    allocator::Allocator,
    ast::ast::Program,
    codegen::Codegen,
    parser::{ParseOptions, Parser},
    semantic::SemanticBuilder,
    span::{ContentEq, GetSpan, SourceType},
};
pub use record_guard::{RecordSchema, SchemaType};

/// The exact direct dependency release; transitive versions live in Cargo.lock.
pub const OXC_VERSION: &str = "0.162.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Parse,
    Scope,
    SourceType,
    RoundTrip,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub phase: Phase,
    pub diagnostics: Vec<String>,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.phase, self.diagnostics.join("; "))
    }
}

impl std::error::Error for Error {}

/// One binding and the source ranges of references resolving to it.
/// Ranges are UTF-8 byte offsets, not persistent IDs or source certificates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    pub name: String,
    pub declaration: Range<u32>,
    pub references: Vec<Range<u32>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeReport {
    pub bindings: Vec<Binding>,
    /// Diagnostic parsing reports unbound names. Restricted generation rejects them.
    pub unresolved: Vec<String>,
}

fn check_module(program: &Program<'_>) -> Result<(), Error> {
    let ty = program.source_type;
    if !ty.is_module() || !ty.is_javascript() || ty.is_jsx() {
        return Err(Error {
            phase: Phase::SourceType,
            diagnostics: vec!["expected a JavaScript module without JSX".into()],
        });
    }
    Ok(())
}

/// Analyse a constructed or parsed module, including Oxc's semantic syntax checks.
/// This mutates Oxc's interior analysis IDs. Call after completing AST construction.
/// Oxc does not validate arbitrary AST construction or establish runtime semantics.
pub(crate) fn analyse_program<'a>(program: &'a Program<'a>) -> Result<ScopeReport, Error> {
    check_module(program)?;
    let result = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(program);
    if !result.diagnostics.is_empty() {
        return Err(Error {
            phase: Phase::Scope,
            diagnostics: result.diagnostics.iter().map(ToString::to_string).collect(),
        });
    }
    let semantic = result.semantic;
    let scoping = semantic.scoping();
    let bindings = scoping
        .symbol_ids()
        .map(|id| {
            let span = scoping.symbol_span(id);
            let mut references: Vec<_> = semantic
                .symbol_references(id)
                .map(|reference| {
                    let span = semantic.nodes().get_node(reference.node_id()).span();
                    span.start..span.end
                })
                .collect();
            references.sort_by_key(|span| (span.start, span.end));
            Binding {
                name: scoping.symbol_name(id).into(),
                declaration: span.start..span.end,
                references,
            }
        })
        .collect();
    let mut unresolved: Vec<_> = scoping
        .root_unresolved_references()
        .keys()
        .map(|name| name.to_string())
        .collect();
    unresolved.sort();
    Ok(ScopeReport {
        bindings,
        unresolved,
    })
}

/// Parse an ES module and reject *all* parser diagnostics, including recovered
/// errors, before running scope analysis with semantic syntax checks enabled.
pub fn analyse_module(source: &str) -> Result<ScopeReport, Error> {
    analyse_source(source, None)
}

/// Print a compiler-owned runtime template with its lowered functions. This
/// cannot produce a builder expression or introduce raw text into a builder.
/// The caller still owns Rust validation and must never accept JS from LLBC.
pub fn print_runtime_module(source: &str) -> Result<String, Error> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs())
        .with_options(ParseOptions {
            preserve_parens: false,
            ..ParseOptions::default()
        })
        .parse();
    if parsed.fatal_error || !parsed.diagnostics.is_empty() {
        return Err(Error {
            phase: Phase::Parse,
            diagnostics: parsed.diagnostics.iter().map(ToString::to_string).collect(),
        });
    }
    if parsed.program.body.iter().any(|s| {
        !matches!(
            s,
            oxc::ast::ast::Statement::FunctionDeclaration(_)
                | oxc::ast::ast::Statement::ClassDeclaration(_)
                | oxc::ast::ast::Statement::VariableDeclaration(_)
                | oxc::ast::ast::Statement::ExportNamedDeclaration(_)
        )
    }) {
        return Err(Error {
            phase: Phase::Scope,
            diagnostics: vec!["unexpected runtime module statement".into()],
        });
    }
    let (code, report) = generate_module(&parsed.program)?;
    let unexpected: Vec<_> = report
        .unresolved
        .into_iter()
        .filter(|name| {
            !matches!(
                name.as_str(),
                "Array"
                    | "ArrayBuffer"
                    | "BigInt"
                    | "DataView"
                    | "Error"
                    | "Math"
                    | "Number"
                    | "Object"
                    | "RangeError"
                    | "Symbol"
                    | "TypeError"
                    | "Uint8Array"
                    | "Uint32Array"
                    | "undefined"
                    | "Infinity"
                    | "NaN"
            )
        })
        .collect();
    if !unexpected.is_empty() {
        return Err(Error {
            phase: Phase::Scope,
            diagnostics: unexpected,
        });
    }
    Ok(code)
}

#[test]
fn runtime_templates_are_standalone() {
    assert!(print_runtime_module("import x from 'x'").is_err());
    assert!(print_runtime_module("function f() { return missing(); }").is_err());
    assert!(print_runtime_module("function f() { return 1 + ; }").is_err());
    assert!(print_runtime_module("function f(a) { return (a+1)*2; } export { f };").is_ok());
}

fn analyse_source(source: &str, expected: Option<&Program<'_>>) -> Result<ScopeReport, Error> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs())
        .with_options(ParseOptions {
            preserve_parens: expected.is_none(),
            ..ParseOptions::default()
        })
        .parse();
    if parsed.fatal_error || !parsed.diagnostics.is_empty() {
        return Err(Error {
            phase: Phase::Parse,
            diagnostics: parsed.diagnostics.iter().map(ToString::to_string).collect(),
        });
    }
    if expected.is_some_and(|program| !program.content_eq(&parsed.program)) {
        return Err(Error {
            phase: Phase::RoundTrip,
            diagnostics: vec!["printed JavaScript changed the constructed syntax tree".into()],
        });
    }
    analyse_program(&parsed.program)
}

/// Print a module after scope/syntax analysis. No minifier or transformer runs.
/// Reparse the emitted bytes, compare syntax trees without spans or redundant
/// parentheses, and independently analyse the parsed bindings.
pub(crate) fn generate_module<'a>(
    program: &'a Program<'a>,
) -> Result<(String, ScopeReport), Error> {
    analyse_program(program)?;
    let source = Codegen::new().build(program).code;
    let scopes = analyse_source(&source, Some(program))?;
    Ok((source, scopes))
}

#[cfg(test)]
#[path = "oxc_tests.rs"]
mod integration;
