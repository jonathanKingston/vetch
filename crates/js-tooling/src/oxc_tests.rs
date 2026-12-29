use std::{
    io::Write,
    process::{Command, Stdio},
};

use crate::{
    Phase,
    allocator::{Allocator, ArenaVec},
    analyse_module, analyse_program, analyse_source,
    ast::{ast::*, builder::AstBuilder},
    generate_module,
    span::{SPAN, SourceType},
    syntax::operator::BinaryOperator,
};

fn fixture<'a>(allocator: &'a Allocator) -> Program<'a> {
    let ast = AstBuilder::new_fresh(allocator);
    let parameter = FormalParameter::new(
        SPAN,
        ArenaVec::new_in(&ast),
        BindingPattern::new_binding_identifier(SPAN, "x", &ast),
        None,
        None,
        false,
        None,
        false,
        false,
        &ast,
    );
    let params = FormalParameters::boxed(
        SPAN,
        FormalParameterKind::FormalParameter,
        ArenaVec::from_array_in([parameter], &ast),
        None,
        &ast,
    );
    let sum = Expression::new_binary_expression(
        SPAN,
        Expression::new_identifier(SPAN, "x", &ast),
        BinaryOperator::Addition,
        Expression::new_numeric_literal(SPAN, 1.0, None, &ast),
        &ast,
    );
    let product = Expression::new_binary_expression(
        SPAN,
        sum,
        BinaryOperator::Multiplication,
        Expression::new_numeric_literal(SPAN, 2.0, None, &ast),
        &ast,
    );
    let function = Declaration::new_function_declaration(
        SPAN,
        FunctionType::FunctionDeclaration,
        Some(BindingIdentifier::new(SPAN, "calculate", &ast)),
        false,
        false,
        false,
        None,
        None,
        params,
        None,
        Some(FunctionBody::boxed(
            SPAN,
            ArenaVec::new_in(&ast),
            ArenaVec::from_array_in(
                [Statement::new_return_statement(SPAN, Some(product), &ast)],
                &ast,
            ),
            &ast,
        )),
        &ast,
    );
    let text = Declaration::new_function_declaration(
        SPAN,
        FunctionType::FunctionDeclaration,
        Some(BindingIdentifier::new(SPAN, "text", &ast)),
        false,
        false,
        false,
        None,
        None,
        FormalParameters::boxed(
            SPAN,
            FormalParameterKind::FormalParameter,
            ArenaVec::new_in(&ast),
            None,
            &ast,
        ),
        None,
        Some(FunctionBody::boxed(
            SPAN,
            ArenaVec::new_in(&ast),
            ArenaVec::from_array_in(
                [Statement::new_return_statement(
                    SPAN,
                    Some(Expression::new_string_literal(
                        SPAN,
                        "quote\" slash\\ newline\n nul\0 🌍\u{2028}",
                        None,
                        &ast,
                    )),
                    &ast,
                )],
                &ast,
            ),
            &ast,
        )),
        &ast,
    );
    Program::new(
        SPAN,
        SourceType::mjs(),
        "",
        ArenaVec::new_in(&ast),
        None,
        ArenaVec::new_in(&ast),
        ArenaVec::from_array_in(
            [
                Statement::new_export_declaration(SPAN, function, &ast),
                Statement::new_export_declaration(SPAN, text, &ast),
            ],
            &ast,
        ),
        &ast,
    )
}

fn node(arguments: &[&str], source: &str) -> String {
    let mut child = Command::new("node")
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Node is required, as in the production verification suite");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn constructed_ast_prints_reparses_and_executes() {
    let allocator = Allocator::default();
    let program = fixture(&allocator);
    let before = analyse_program(&program).unwrap();
    assert!(before.unresolved.is_empty());
    assert_eq!(
        before
            .bindings
            .iter()
            .find(|b| b.name == "x")
            .unwrap()
            .references
            .len(),
        1
    );
    let (source, after) = generate_module(&program).unwrap();
    assert!(after.unresolved.is_empty());
    assert_eq!(
        after
            .bindings
            .iter()
            .find(|b| b.name == "x")
            .unwrap()
            .references
            .len(),
        1
    );
    // V8 supplies an independent syntax check; execution verifies precedence and
    // literal values rather than merely snapshotting Oxc's formatting.
    node(&["--input-type=module", "--check"], &source);
    let harness = "\nconsole.log(calculate(20)); console.log(JSON.stringify(text()));";
    let output = node(&["--input-type=module"], &(source + harness));
    let mut lines = output.lines();
    assert_eq!(lines.next(), Some("42"));
    assert_eq!(
        lines.next(),
        Some("\"quote\\\" slash\\\\ newline\\n nul\\u0000 🌍\u{2028}\"")
    );
    assert_eq!(lines.next(), None);
}

#[test]
fn round_trip_checks_operators_even_when_bindings_agree() {
    let allocator = Allocator::default();
    let program = fixture(&allocator);
    let (source, scopes) = generate_module(&program).unwrap();
    let changed = source.replacen(" + 1", " - 1", 1);
    assert_ne!(changed, source);
    assert_eq!(analyse_module(&changed).unwrap(), scopes);
    assert_eq!(
        analyse_source(&changed, Some(&program)).unwrap_err().phase,
        Phase::RoundTrip
    );
}

#[test]
fn imported_bindings_and_nested_shadowing_resolve_to_the_right_declarations() {
    let source = "import { value as imported } from './host.mjs';\n\
        export function outer(value) {\n\
          function inner(value) { return value; }\n\
          return imported + inner(value) + host;\n\
        }";
    let report = analyse_module(source).unwrap();
    assert_eq!(report.unresolved, ["host"]);
    let values: Vec<_> = report
        .bindings
        .iter()
        .filter(|b| b.name == "value")
        .collect();
    assert_eq!(values.len(), 2);
    assert_ne!(values[0].declaration, values[1].declaration);
    let inner_return = source.find("return value").unwrap() as u32 + 7;
    let outer_use = source.rfind("inner(value)").unwrap() as u32 + 6;
    for binding in values {
        assert_eq!(binding.references.len(), 1);
        let expected = if binding.declaration.start < source.find("function inner").unwrap() as u32
        {
            outer_use
        } else {
            inner_return
        };
        assert_eq!(binding.references[0], expected..expected + 5);
    }
    let imported = report
        .bindings
        .iter()
        .find(|b| b.name == "imported")
        .unwrap();
    assert_eq!(imported.references.len(), 1);
}

#[test]
fn fatal_and_recovered_parser_errors_are_refused() {
    for source in ["export function (", "foo();\n'unterminated"] {
        assert_eq!(analyse_module(source).unwrap_err().phase, Phase::Parse);
    }
    // Ensure the second fixture specifically exercises non-fatal recovery.
    let allocator = Allocator::default();
    let parsed =
        oxc::parser::Parser::new(&allocator, "foo();\n'unterminated", SourceType::mjs()).parse();
    assert!(!parsed.fatal_error);
    assert!(!parsed.diagnostics.is_empty());
}

#[test]
fn semantic_syntax_errors_are_refused() {
    for source in ["let value = 1; let value = 2;", "export { missing };"] {
        assert_eq!(analyse_module(source).unwrap_err().phase, Phase::Scope);
    }
}

#[test]
fn non_javascript_module_asts_are_refused() {
    let allocator = Allocator::default();
    let mut program = fixture(&allocator);
    program.source_type = SourceType::cjs();
    assert_eq!(
        generate_module(&program).unwrap_err().phase,
        Phase::SourceType
    );
    program.source_type = SourceType::ts();
    assert_eq!(
        generate_module(&program).unwrap_err().phase,
        Phase::SourceType
    );
}
