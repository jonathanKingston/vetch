// Independent check for a pinned printer repair. This accepts only the
// shapes printed here. The caller must also check the original input and
// the entire repaired file against its pinned source and kernel oracle.
import assert from 'node:assert/strict';
import {llbcTables, llbcPath} from './llbc.mjs';
import {literal} from './aeneas_promoted_printer.mjs';

function qualified(path) {
  return path.map(({Ident})=>{
    assert(Ident && Ident[1]===0 && /^[A-Za-z_]\w*$/.test(Ident[0]),'unsupported promoted operand owner');
    return Ident[0];
  }).join('.');
}

function stringEdits(lines,doc) {
  assert.equal(doc.charon_version,'0.1.343');
  assert.equal(doc.has_errors,false);
  const {preset,crate_name,fun_decls,global_decls}=llbcTables(doc.translated);
  assert.equal(preset,'Aeneas');
  const pending=new Set();
  for (const [index,g] of global_decls.entries()) {
    const value=g?.value?.Untagged?.kind?.Str;
    if(typeof value!=='string'||!value.match(/['"]/))continue;
    assert.equal(g.def_id,index);
    pending.add(index);
  }
  const expected=pending.size;
  for (const [index,fn] of fun_decls.entries()){
    const statements=fn?.body?.Structured?.body?.statements??[];
    const refs=statements.map(s=>s.kind.Assign?.[1]?.Ref).filter(r=>{
      const id=r?.place.kind.Global?.id;
      return id!==undefined && /['"]/.test(global_decls[id]?.value?.Untagged?.kind?.Str??'');
    });
    if(!refs.length)continue;
    assert.equal(fn.def_id,index);
    const [krate,...path]=llbcPath(fn.item_meta.name);
    assert.deepEqual(krate,{Ident:[crate_name,0]});
    const head='def '+qualified(path)+' ';
    const positions=lines.flatMap((s,i)=>s.startsWith(head)?[i]:[]);
    assert.equal(positions.length,1,'ambiguous or missing owner');
    let position=positions[0];
    const end=lines.indexOf('',position);
    assert(end>position,'unterminated definition');
    for(const ref of refs){
      const {id}=ref.place.kind.Global;
      assert(pending.delete(id),'reused promoted operand');
      const value=literal(ref,global_decls);
      const g=global_decls[id];
      assert.deepEqual(g.item_meta.name.Untagged.parent,fn.item_meta.name,'foreign promoted operand');
      assert.deepEqual(ref.place.ty,g.value.Untagged.ty);
      assert.deepEqual(ref.ptr_metadata.Const.Untagged.ty,{Untagged:{Scalar:{Integer:{Unsigned:'Usize'}}}});
      assert(!/[^\t\n\r\x20-\x7e]/.test(value),'unsupported quoted literal');
      const quoted=JSON.stringify(value);
      const raw=quoted.replaceAll('\\"','"').replaceAll("'","\\'");
      const matches=[];
      for(let i=position+1;i<end;i++){
        const s=lines[i];
        const start=s.indexOf(raw);
        if(start===-1)continue;
        const prefix=s.slice(0,start), suffix=s.slice(start+raw.length);
        const inline=prefix.endsWith('(toStr ');
        const wrapped=lines[i-1].endsWith('(toStr') && /^ +$/.test(prefix);
        assert((inline||wrapped) && suffix.startsWith(')') && s.lastIndexOf(raw)===start,
          'expected a complete toStr operand');
        matches.push(i);
      }
      assert.equal(matches.length,1,'missing, ambiguous or misordered quoted literal');
      [position]=matches;
      lines[position]=lines[position].replace(raw,()=>quoted);
    }
  }
  assert.equal(pending.size,0,'unmatched quoted global');
  return expected;
}

export function checkedOperands(raw,original){
  const lines=raw.split('\n');
  const counts={literals:stringEdits(lines,original),calls:0,branches:0};
  const booleans=new Set();
  for(const line of lines){
    const m=line.match(/^(?:axiom|def) (\S+) .+ (?:→|:) Result Bool(?: := do)?$/);
    if(m){
      assert(!booleans.has(m[1]),'duplicate boolean signature');
      booleans.add(m[1]);
    }
  }
  // Only propagate a known Bool return type or the type of a literal
  // false arm. No replacement changes a branch, argument or comparison.
  const result=[];
  for(let i=0;i<lines.length;i++){
    const line=lines[i];
    const m=line.match(/^( +)(let \w+ ←)(?: (.+))?$/);
    if(!m){result.push(line);continue;}
    const [,indent,binder,rhs]=m;
    if(rhs && booleans.has(rhs.split(' ')[0])){
      result.push(indent+binder+' ('+rhs+' : Result Bool)');
      counts.calls++;
    }else if(rhs && /^if [\w.]+ = \d+#u32$/.test(rhs) &&
        lines[i+1]?.trim()==='then ok false' &&
        /^ +else ok \([\w.]+ = \d+#u32\)$/.test(lines[i+2])){
      result.push(indent+binder,indent+'  ('+rhs,indent+'   then ok false',
        indent+'   '+lines[i+2].trim()+' : Result Bool)');
      i+=2;counts.branches++;
    }else if(!rhs && /^ +match \w+ with$/.test(lines[i+1]) &&
        lines[i+2]?.trim()==='| none => ok false' &&
        /^ +\| some (\w+) => ok \(\1 = \w+\)$/.test(lines[i+3])){
      result.push(line,indent+'  ('+lines[i+1].trim(),indent+'   '+lines[i+2].trim(),
        indent+'   '+lines[i+3].trim()+' : Result Bool)');
      i+=3;counts.branches++;
    }else result.push(line);
  }
  return {source:result.join('\n'),counts};
}
