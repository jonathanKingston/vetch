// Each challenge starts from the unchanged Charon output. Locate declarations
// by their test names and assert that each edit actually changes its witness.
import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';

export function mutations(input) {
  const cases=[];
  function edit(id,change) {
    const tree=structuredClone(input);
    const names=Object.fromEntries(llbcDecls(tree.translated.fun_decls).filter(f=>f?.item_meta.is_local&&f.src==='Normal')
      .map(f=>[f.item_meta.name.Untagged.elem.Ident[0],f]));
    const rows=name=>names[name].body.Structured.body.statements;
    const row=(name,i)=>rows(name)[i].kind;
    const declaration=name=>names[name];
    const root=i=>row('mount',i);
    const click=i=>row('on_click',i);
    const order=rows('mount');
    change({declaration,tree,rows,row,root,click,order});
    assert.notDeepEqual(tree,input,id);
    cases.push([id,tree]);
  }
  edit('wrong-state',({declaration})=>declaration('mount').signature.output=declaration('handle').signature.output);
  edit('hidden-target',({declaration})=>declaration('on_tick').item_meta.attr_info.public=true);
  edit('unsafe-target',({declaration})=>declaration('on_click').signature.is_unsafe=true);
  edit('wrong-receiver',({declaration})=>declaration('on_click').signature.inputs[0].Untagged.Ref[2]='Shared');
  edit('late-bound',({declaration})=>declaration('on_tick').generics.regions[0].late_bound=false);
  edit('host-region',({declaration})=>declaration('host_timer_function').signature.inputs[0].Untagged.FnPtr.skip_binder.inputs[0].Untagged.Ref[0].Var.Bound=[1,0]);
  edit('wrong-item',({root,declaration})=>root(14).Assign[1].UnaryOp[1].Const.Untagged.kind.FnDef.kind.Fun=declaration('on_tick').def_id);
  edit('both-item-ids',({root,declaration})=>{
    const item=root(14).Assign[1].UnaryOp[1].Const.Untagged;
    const id=declaration('on_tick').def_id;
    item.kind.FnDef.kind.Fun=id;
    item.ty.Untagged.FnDef.skip_binder.kind.Fun=id;
  });
  edit('unbound-cast',({root})=>root(25).Assign[1].UnaryOp[1].Const.Untagged.kind.FnDef.generics.regions[0].Body=999);
  edit('copy-trait',({row})=>row('register',3).Assign[1].Use[0].Copy[1].Untagged.trait_decl_ref.id=999);
  edit('escape',({order})=>order.splice(16,0,structuredClone(order[14])));
  edit('wrong-call',({root,declaration})=>root(26).Call.call.func.Regular.kind.Fun=declaration('host_event_function').def_id);
  edit('after-drop',({order})=>[order[15],order[16]]=[order[16],order[15]]);
  edit('missing-cleanup',({root})=>root(28).Call.on_unwind.statements.shift());
  edit('unwind-target',({root})=>root(26).Call.on_unwind.statements[0].kind.Drop.fn_ptr.kind.Fun=999);
  edit('moved-drop',({root})=>root(5).Drop.kind='Unconditional');
  edit('fresh-vector',({root})=>root(3).Call.call.func.Regular.kind.Fun=999);
  edit('capture-field',({root})=>root(22).Assign[1].Ref.place.kind.Projection[1].Field[1]=0);
  edit('reborrow',({root})=>root(12).Assign[1].Ref.kind='Shared');
  edit('wrong-push',({root})=>root(28).Call.call.func.Regular.kind.Fun=999);
  edit('wrong-operand',({click})=>click(2).Assign[1].BinaryOp[0]={Sub:'Panic'});
  edit('wrong-write',({click})=>click(3).Assign[0].kind.Projection[1].Field[1]=1);
  edit('late-read',({rows})=>{
    const body=rows('on_click');
    [body[5],body[3]]=[body[3],body[5]];
  });
  edit('extra-effect',({rows})=>rows('on_tick').push(structuredClone(rows('on_tick')[3])));
  edit('accessor',({row})=>row('handle',1).Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1);
  edit('borrow-lifetime',({declaration})=>declaration('mount').body.Structured.locals.locals[8].ty.Untagged.Ref[0].Body=999);
  edit('not-fresh',({root})=>root(32).Assign[1].Use[0].Move.kind.Local=0);
  return cases;
}
