// Pinned nightly only. The body grammar uses only fixed tokens and numbers.
// Source names appear in layout headers and never become Lean terms.
#![feature(rustc_private)]
#![forbid(unsafe_code)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
use rustc_driver::{Callbacks, Compilation};
use rustc_middle::{
    mir::*,
    ty::{self, TyCtxt},
};

fn place(p: Place<'_>) -> String {
    let mut fields = vec![];
    let mut variant = None;
    for step in p.projection {
        match step {
            ProjectionElem::Deref => fields.push(".deref".to_owned()),
            ProjectionElem::Downcast(_, v) => assert!(variant.replace(v.index()).is_none()),
            ProjectionElem::Field(f, _) => {
                let v = variant
                    .take()
                    .map_or("none".into(), |i| format!("(some {i})"));
                fields.push(format!(".field {v} {}", f.index()));
            }
            _ => panic!("unsupported projection"),
        }
    }
    assert!(variant.is_none());
    format!("({}, [{}])", p.local.index(), fields.join(", "))
}

fn operand(op: &Operand<'_>) -> String {
    match op {
        Operand::Copy(p) => format!("copy {}", place(*p)),
        Operand::Move(p) => format!("move {}", place(*p)),
        Operand::Constant(c) => {
            let value = c.const_;
            match value.ty().kind() {
                ty::Bool => format!("pure (.bit {})", value.try_to_bool().unwrap()),
                ty::Uint(ty::UintTy::U32) => {
                    let n = u32::from(value.try_to_scalar_int().unwrap());
                    format!("pure (.word (.lit {n}))")
                }
                _ if value.ty().is_unit() => "eval .unit []".to_owned(),
                _ => panic!("unsupported literal"),
            }
        }
        _ => panic!("unsupported operand"),
    }
}

fn rhs<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, value: &Rvalue<'tcx>) -> String {
    match value {
        Rvalue::Use(op, _) => operand(op),
        Rvalue::Discriminant(p) => format!("tagOf {}", place(*p)),
        Rvalue::Ref(_, mode, p) => {
            let name = match mode {
                BorrowKind::Shared => ".shared",
                BorrowKind::Mut {
                    kind: MutBorrowKind::Default,
                } => ".mut",
                BorrowKind::Mut {
                    kind: MutBorrowKind::TwoPhaseBorrow,
                } => ".twoPhase",
                _ => panic!("unsupported loan"),
            };
            format!("ref {name} {}", place(*p))
        }
        Rvalue::Cast(CastKind::Transmute, op, dst) => {
            let context = |t: ty::Ty<'tcx>| match t.kind() {
                ty::Ref(_, inner, Mutability::Mut)
                    if tcx.def_path_str(inner.ty_adt_def().unwrap().did())
                        == "std::task::Context" =>
                {
                    "ref"
                }
                ty::Adt(d, args)
                    if tcx.def_path_str(d.did()) == "std::ptr::NonNull"
                        && tcx.def_path_str(args.type_at(0).ty_adt_def().unwrap().did())
                            == "std::task::Context" =>
                {
                    "ptr"
                }
                _ => panic!("unexpected cast type"),
            };
            assert_ne!(context(op.ty(&body.local_decls, tcx)), context(*dst));
            format!("eval .transmute [{}]", operand(op))
        }
        Rvalue::Aggregate(kind, args) => {
            let op = match &**kind {
                AggregateKind::Coroutine(id, _) if tcx.parent(*id) == body.source.def_id() => {
                    "(.frame 0)".to_owned()
                }
                AggregateKind::Tuple if args.is_empty() => ".unit".to_owned(),
                AggregateKind::Adt(id, v, _, _, None) => match tcx.def_path_str(*id).as_str() {
                    "std::task::Poll" => format!("(.reply {})", v.index()),
                    "std::future::ResumeTy" => ".resume".to_owned(),
                    _ if id.is_local() => {
                        child(tcx, value.ty(&body.local_decls, tcx));
                        ".child".to_owned()
                    }
                    _ => panic!("unsupported ADT"),
                },
                _ => panic!("unsupported aggregate"),
            };
            format!(
                "eval {op} [{}]",
                args.iter().map(operand).collect::<Vec<_>>().join(", ")
            )
        }
        _ => panic!("unsupported assignment"),
    }
}

const RECEIVER: &str = "vetch_async_host::Receiver";

fn receiver<'tcx>(tcx: TyCtxt<'tcx>, value: ty::Ty<'tcx>) -> bool {
    let ty::Adt(def, args) = value.kind() else {
        return false;
    };
    !def.did().is_local() && args.is_empty() && tcx.def_path_str(def.did()) == RECEIVER
}

fn child<'tcx>(tcx: TyCtxt<'tcx>, value: ty::Ty<'tcx>) -> String {
    let ty::Adt(def, args) = value.kind() else {
        panic!("expected awaited ADT");
    };
    let name = tcx.def_path_str(def.did());
    match name.as_str() {
        "std::future::Ready" => assert!(args.len() == 1 && args.type_at(0) == tcx.types.u32),
        RECEIVER => assert!(receiver(tcx, value)),
        _ if def.did().is_local() && def.is_struct() && args.is_empty() => {
            let fields = &def.non_enum_variant().fields;
            assert_eq!(
                fields
                    .iter()
                    .map(|field| field.ty(tcx, *args).skip_normalization())
                    .collect::<Vec<_>>(),
                [tcx.types.bool, tcx.types.u32]
            );
        }
        _ => panic!("unknown child"),
    }
    name
}

fn method<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> &'static str {
    let (def, args) = func.const_fn_def().unwrap();
    match tcx.def_path_str(def).as_str() {
        "std::future::IntoFuture::into_future" => ".intoFuture",
        "std::future::ready" => ".ready",
        "std::future::Future::poll" => match child(tcx, args.type_at(0)).as_str() {
            "std::future::Ready" => ".pollReady",
            RECEIVER => ".pollReceiver",
            _ => "(.poll childPoll)",
        },
        "std::pin::Pin::<Ptr>::new_unchecked" => ".newUnchecked",
        "std::ops::Deref::deref" => ".deref",
        "std::ops::DerefMut::deref_mut" => ".derefMut",
        "std::task::Context::<'a>::waker" => ".waker",
        "std::task::Waker::wake_by_ref" => ".wakeByRef",
        "core::num::<impl u32>::wrapping_add" => ".wrappingAdd",
        other => panic!("unknown call {other}"),
    }
}

fn emit<'tcx>(tcx: TyCtxt<'tcx>, name: &str, body: &Body<'tcx>) {
    println!("body {name} {}", body.arg_count);
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        println!("bb {}", bb.index());
        for s in &data.statements {
            match &s.kind {
                StatementKind::StorageLive(n) => println!("live {}", n.index()),
                StatementKind::StorageDead(n) => println!("dead {}", n.index()),
                StatementKind::Nop => (),
                StatementKind::Assign(a) => {
                    let (dst, x) = &**a;
                    println!("assign {} ({})", place(*dst), rhs(tcx, body, x));
                }
                StatementKind::SetDiscriminant {
                    place: p,
                    variant_index: v,
                } => println!("setTag {} {}", place(**p), v.index()),
                _ => panic!("unsupported statement"),
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } => {
                let op = method(tcx, func);
                let operands = args
                    .iter()
                    .map(|a| operand(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                println!("assign {} (eval {op} [{operands}])", place(*destination));
                println!("goto {}", next.index());
            }
            TerminatorKind::Drop {
                place: p,
                target,
                unwind: _,
                replace: false,
                drop: None,
            } => {
                assert!(receiver(tcx, p.ty(&body.local_decls, tcx).ty));
                println!("dropAt {}", place(*p));
                println!("goto {}", target.index());
            }
            TerminatorKind::Goto { target, .. } => println!("goto {}", target.index()),
            TerminatorKind::SwitchInt { discr, targets } => {
                let mut arms = targets
                    .iter()
                    .map(|(s, t)| format!("{s}:{}", t.index()))
                    .collect::<Vec<_>>();
                let other = targets.otherwise();
                let fallback = &body.basic_blocks[other];
                if !(fallback.statements.is_empty()
                    && matches!(fallback.terminator().kind, TerminatorKind::Unreachable))
                {
                    arms.push(format!("_:{}", other.index()));
                }
                println!("switch {} | {}", operand(discr), arms.join(" "));
            }
            TerminatorKind::Return => println!("finish"),
            TerminatorKind::Assert {
                cond: Operand::Constant(c),
                expected: true,
                msg,
                ..
            } if c.const_.try_to_bool() == Some(false)
                && matches!(
                    **msg,
                    AssertKind::ResumedAfterPanic(_) | AssertKind::ResumedAfterReturn(_)
                ) =>
            {
                println!("failure")
            }
            TerminatorKind::Unreachable => println!("unreachable"),
            _ => panic!("unsupported terminator"),
        }
    }
}

struct Probe;
impl Callbacks for Probe {
    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        for id in tcx.hir_body_owners() {
            let body = tcx.optimized_mir(id.to_def_id());
            if let Some(layout) = body.coroutine_layout_raw() {
                let parent = tcx.parent(id.to_def_id());
                println!("task {}", tcx.def_path_str(parent));
                for slot in &layout.field_tys {
                    match slot.ty.kind() {
                        ty::Bool => println!("slot bool"),
                        ty::Uint(ty::UintTy::U32) => println!("slot u32"),
                        _ => println!("slot {}", child(tcx, slot.ty)),
                    }
                }
                for (v, slots) in layout.variant_fields.iter_enumerated() {
                    println!(
                        "variant {} {}",
                        v.index(),
                        slots
                            .iter()
                            .map(|s| s.index().to_string())
                            .collect::<Vec<_>>()
                            .join(",")
                    );
                }
                emit(tcx, "ctor", tcx.optimized_mir(parent));
                emit(tcx, "resume", body);
                emit(tcx, "drop", body.coroutine_drop().unwrap());
            } else if tcx.item_name(id.to_def_id()).as_str() == "poll" {
                emit(tcx, "child", body);
            }
        }
        Compilation::Stop
    }
}

fn main() {
    rustc_driver::compiler_entrypoint(&std::env::args().collect::<Vec<_>>(), &mut Probe);
}
