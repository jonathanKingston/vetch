use core_ir::*;

#[test]
fn a_typed_core_host_call_requires_a_backend_mapping() {
    let ty = Type::UInt(UInt::U32);
    let function = Function {
        parameters: vec![],
        result: ty,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![Instruction {
                result: ValueId(0),
                operation: Operation::HostCall {
                    capability: HostCapabilityId(0),
                    arguments: vec![],
                },
            }],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let unit = CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![],
        vec![],
        vec![HostCapability {
            name: "read_count".into(),
            parameters: vec![],
            result: ty,
        }],
    )
    .unwrap();
    assert!(matches!(
        backend_js::lower_closed_calls(&unit),
        Err(backend_js::LoweringError::UnsupportedSignature),
    ));
    assert!(matches!(
        backend_js::lower_unit(&unit),
        Err(backend_js::LoweringError::UnsupportedOperation(ValueId(0))),
    ));
}
