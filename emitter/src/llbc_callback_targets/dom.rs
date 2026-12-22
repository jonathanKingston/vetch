//! DOM registration may occur inside a branch or a private constructor.
//! Check the entire cast/call lifetime and the exact forwarding wrapper.
//! The enclosing translator checks branch reachability and drop-only unwind.
use super::{Context, Frame, Id, Result, Value, flow, json, l, types};
use crate::llbc_host_capabilities::ResolvedCapability;

pub(crate) struct Registration {
    pub host: Id,
    pub target: Id,
    pub destination: Id,
}

pub(crate) fn registration(
    source: &l::Source,
    hosts: &[ResolvedCapability],
    caller: &l::Declaration,
    statements: &[Value],
    temp: Id,
) -> Result<Registration> {
    let invalid = "expected one checked named DOM callback transfer";
    let cx = Context {
        source,
        functions: source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        hosts: hosts.iter().map(|h| h.declaration).collect(),
    };
    let mut frame = Frame::new(caller)?;
    let [live, assign, invoke, dead] = statements else {
        return Err(invalid.into());
    };
    frame.statements = statements;
    let pointer = frame.ty(temp)?;
    let place = json!({"kind":{"Local":temp},"ty":pointer});
    let call = &invoke["kind"]["Call"];
    let wrapper = cx.function(types::id(&call["call"]["func"]["Regular"]["kind"]["Fun"])?)?;
    let out = types::id(&call["dest"]["kind"]["Local"])?;
    if temp <= frame.inputs.len()
        || pointer["Untagged"].get("FnPtr").is_none()
        || frame.locals[temp].get("drop_flag_for") != Some(&Value::Null)
        || frame.locals[temp]["borrowck_constraints"] != json!([])
        || live["kind"] != json!({"StorageLive":temp})
        || dead["kind"] != json!({"StorageDead":temp})
        || assign["kind"]["Assign"][0] != place
        || call["call"]
            != json!({"func":{"Regular":{"kind":{"Fun":wrapper.def_id},"generics":types::arguments(&[])}},
                            "args":[{"Move":place}],"safety":"Inherit"})
        || call["dest"] != json!({"kind":{"Local":out},"ty":frame.ty(out)?})
        || wrapper.signature["inputs"] != json!([pointer])
        || wrapper.signature["output"] != *frame.ty(out)?
        || flow::mentions(&call["on_unwind"], &[temp].into(), None)
    {
        return Err(invalid.into());
    }
    let target = frame.named_item(1, pointer)?;
    let helper = Frame::new(wrapper)?;
    let edges = helper.transfers(&cx, Some(1))?;
    let [edge] = edges.as_slice() else {
        return Err(invalid.into());
    };
    let ss = helper.statements;
    let host = cx.function(edge.callee)?;
    if ss.len() != 7
        || ss[0]["kind"] != json!({"StorageLive":0})
        || ss[5]["kind"] != json!({"StorageDead":1})
        || edge.assignment != 2
        || edge.argument != 0
        || edge.destination != 0
        || !cx.hosts.contains(&edge.callee)
        || host.signature["inputs"] != json!([pointer])
        || host.signature["output"] != wrapper.signature["output"]
    {
        return Err(invalid.into());
    }
    types::check_target(cx.function(target)?, pointer)?;
    Ok(Registration {
        host: edge.callee,
        target,
        destination: out,
    })
}
