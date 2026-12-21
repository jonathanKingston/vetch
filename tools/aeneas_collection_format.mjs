// Recover a framed row formatter from the normalized Aeneas source.
// The equations below constrain both the calls and their argument order.
import assert from 'node:assert/strict';

function name(value) {
  assert.match(value,/^[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*$/);
  return value;
}
function definition(source,id){
  const defs=source.split('\ndef ').filter(s=>s.startsWith(id+' ')||s.startsWith(id+'\n'));
  assert.equal(defs.length,1,'expected one definition for '+id);
  return defs[0].split('\n\n')[0];
}
function literals(s){
  return [...s.matchAll(/\(toStr\s+("(?:[^"\\]|\\.)*")\)/gu)].map(m=>JSON.parse(m[1]));
}
export function formatter(source,p,entry){
  const main=definition(source,entry),loop=definition(source,entry+'_loop.body');
  const header=literals(main),parts=literals(loop);
  assert.equal(header.length,4);
  assert.equal(parts.length,7);
  const q=n=>p.module+'.'+name(n);
  const [,number]=main.match(/← ([\w.]+) \w+\.\w+\s/);
  const [,text]=loop.match(/← alloc\.string\.String\.as_str \w+\.\w+\s+let \w+ ← ([\w.]+) \w+/);
  const end=header.pop(),[separator,truth,falsity,...fields]=parts;
  return {root:q(entry),number:q(number),text:q(text),header,separator,flags:[truth,falsity],fields,end};
}

function literal(s){
  assert.equal(typeof s,'string');
  assert.doesNotMatch(s,/[\u0000-\u001f\ud800-\udfff]/u);
  return '(toStr '+JSON.stringify(s)+')';
}

export function formatterClaims(p,theorem){
  const {output:[snapshot,[schema,limit,items]],element:[saved,[id,completed,raw]]}=p.reads[1][1].map;
  const {root,number,text,header,separator,flags,fields,end}=p.restore.writer;
  for(const target of [root,number,text])name(target);
  const [a,b,c]=header.map(literal),[x,y,z,w]=fields.map(literal),[yes,no]=flags.map(literal);
  const args=`(xs : alloc.vec.Vec ${saved}) (s : String) (i : Std.U32)`;
  theorem('writer_body',`${args} :
    ${root}_loop.body xs s i = (do
  let pos ← lift (UScalar.cast .Usize i)
  let size := alloc.vec.Vec.len xs
  if pos < size then
    let k ← lift (UScalar.cast .Usize i)
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ${saved}) xs k
    let start ← if 0#u32 < i then AeneasBorrowedText.appendView s ${literal(separator)} else ok s
    let flag ← if t.${completed} then ok ${yes} else ok ${no}
    let first ← AeneasBorrowedText.appendView start ${x}
    let digits ← ${number} t.${id}
    let d ← AeneasBorrowedText.borrowOwned digits
    let s1 ← AeneasBorrowedText.appendView first d
    let s2 ← AeneasBorrowedText.appendView s1 ${y}
    let s3 ← AeneasBorrowedText.appendView s2 flag
    let s4 ← AeneasBorrowedText.appendView s3 ${z}
    let input ← AeneasBorrowedText.borrowOwned t.${raw}
    let output ← ${text} input
    let part ← AeneasBorrowedText.borrowOwned output
    let s5 ← AeneasBorrowedText.appendView s4 part
    let result ← AeneasBorrowedText.appendView s5 ${w}
    let step ← i + 1#u32
    ok (cont (result,step))
  else ok (done s))`);
  theorem('writer_loop',`${args} :
    ${root}_loop xs s i = (do
  loop (fun (v,j) => ${root}_loop.body xs v j) (s,i))`);
  theorem('writer_eq',`(r : ${snapshot}) : ${root} r = (do
  let first ← AeneasBorrowedText.toOwned ${a}
  let left ← ${number} r.${schema}
  let l ← AeneasBorrowedText.borrowOwned left
  let s1 ← AeneasBorrowedText.appendView first l
  let s2 ← AeneasBorrowedText.appendView s1 ${b}
  let right ← ${number} r.${limit}
  let v ← AeneasBorrowedText.borrowOwned right
  let s3 ← AeneasBorrowedText.appendView s2 v
  let s4 ← AeneasBorrowedText.appendView s3 ${c}
  let body ← ${root}_loop r.${items} s4 0#u32
  AeneasBorrowedText.appendView body ${literal(end)})`);
}

export function parser(source,p,entry){
  const root=definition(source,entry),loop=definition(source,entry+'_loop.body');
  const q=s=>p.module+'.'+name(s);
  function callee(id){
    const [,type]=definition(source,id).match(/: Result \(Option ([\w.]+)\) :=/);
    const defs=source.split('\nstructure ').filter(s=>s.startsWith(type+' where'));
    assert.equal(defs.length,1);
    const fields=[...defs[0].split('\n\n')[0].matchAll(/^  (\w+) : /gm)].map(m=>name(m[1]));
    assert.equal(fields.length,2);
    return [q(id),[q(type),fields]];
  }
  const [,number]=root.match(/← ([\w.]+) \w+\s+match \w+ with/);
  const [,row]=loop.match(/← ([\w.]+) \w+\s+match \w+ with/);
  const header=literals(root),parts=literals(loop),w=p.restore.writer;
  const close=header.pop(),end=parts.pop();
  assert.deepEqual(header,w.header);
  assert.deepEqual(parts,[w.separator,close]);
  assert.equal(close+end,w.end);
  const parse=definition(source,row);
  const calls=[...parse.matchAll(/← ([\w.]+) \w+\s+match \w+ with/g)].map(m=>m[1]);
  assert.equal(calls.length,3);
  assert.equal(calls[0],number);
  const [,flag,text]=calls;
  assert.deepEqual(literals(parse),w.fields);
  assert.deepEqual(literals(definition(source,flag)),w.flags);
  return {root:q(entry),number:callee(number),row:callee(row),flag:q(flag),text:callee(text),close,end};
}

export function parserClaims(p,theorem){
  const {output:[snapshot,[schema,limit,items]],element:[saved]}=p.reads[1][1].map;
  const {writer,reader}=p.restore;
  const {root,number:[number,[num,[value,rest]]],row:[row,[pair,[element,tail]]]}=reader;
  for(const id of [root,number,num,value,rest,row,pair,element,tail])name(id);
  const [open,second,begin]=writer.header.map(literal);
  const [sep,close,end]=[writer.separator,reader.close,reader.end].map(literal);
  const args=`(x y : Std.U32) (s : String) (rows : alloc.vec.Vec ${saved}) (more : Bool)`;

  const [truth,falsity]=writer.flags.map(literal),[k,b,v,last]=writer.fields.map(literal);
  const {flag,text:[parse,[str,[content,left]]]}=reader;
  const [savedType,[key,completed,raw]]=p.reads[1][1].map.element;
  for(const id of [flag,parse,str,content,left])name(id);
  theorem('reader_flag',`(s : Str) : ${flag} s = (do
  let one ← AeneasBorrowedText.stripPrefix s ${truth}
  match one with
  | none =>
    let zero ← AeneasBorrowedText.stripPrefix s ${falsity}
    match zero with
    | none => ok none
    | some tail =>
      let out ← AeneasBorrowedText.toOwned tail
      ok (some ({ ${value} := 0#u32, ${rest} := out } : ${num}))
  | some tail =>
    let out ← AeneasBorrowedText.toOwned tail
    ok (some ({ ${value} := 1#u32, ${rest} := out } : ${num})))`);
  theorem('reader_row',`(s : Str) : ${row} s = (do
  let a ← AeneasBorrowedText.stripPrefix s ${k}
  match a with
  | none => ok none
  | some start =>
    let id ← ${number} start
    match id with
    | none => ok none
    | some key =>
      let view ← AeneasBorrowedText.borrowOwned key.${rest}
      let b ← AeneasBorrowedText.stripPrefix view ${b}
      match b with
      | none => ok none
      | some start =>
        let parsed ← ${flag} start
        match parsed with
        | none => ok none
        | some bit =>
          let view ← AeneasBorrowedText.borrowOwned bit.${rest}
          let c ← AeneasBorrowedText.stripPrefix view ${v}
          match c with
          | none => ok none
          | some start =>
            let text ← ${parse} start
            match text with
            | none => ok none
            | some (x : ${str}) =>
              let view ← AeneasBorrowedText.borrowOwned x.${left}
              let d ← AeneasBorrowedText.stripPrefix view ${last}
              match d with
              | none => ok none
              | some after =>
                let out ← AeneasBorrowedText.toOwned after
                ok (some ({ ${element} := ({ ${key} := key.${value}, ${completed} := (bit.${value} = 1#u32), ${raw} := x.${content} } : ${savedType}), ${tail} := out } : ${pair})))`);
  theorem('reader_body',`${args} :
    ${root}_loop.body x y s rows more = (do
  if more then
    let view ← AeneasBorrowedText.borrowOwned s
    let parsed ← ${row} view
    match parsed with
    | none => ok (done none)
    | some (r : ${pair}) =>
      let next ← alloc.vec.Vec.push rows r.${element}
      let raw ← AeneasBorrowedText.borrowOwned r.${tail}
      let comma ← AeneasBorrowedText.stripPrefix raw ${sep}
      match comma with
      | none =>
        let finish ← AeneasBorrowedText.stripPrefix raw ${close}
        match finish with
        | none => ok (done none)
        | some after =>
          let text ← AeneasBorrowedText.toOwned after
          ok (cont (text,next,false))
      | some after =>
        let text ← AeneasBorrowedText.toOwned after
        ok (cont (text,next,more))
  else
    let view ← AeneasBorrowedText.borrowOwned s
    let finish ← AeneasBorrowedText.stripPrefix view ${end}
    match finish with
    | none => ok (done none)
    | some after =>
      let complete ← AeneasBorrowedText.isEmpty after
      if complete then ok (done (some ({${schema} := x, ${limit} := y, ${items} := rows} : ${snapshot})))
      else ok (done none))`);
  theorem('reader_loop',`${args} :
    ${root}_loop x y s rows more = (do
  loop (fun (v,rs,m) => ${root}_loop.body x y v rs m) (s,rows,more))`);
  theorem('reader_eq',`(s : Str) : ${root} s = (do
  let a ← AeneasBorrowedText.stripPrefix s ${open}
  match a with
  | none => ok none
  | some part =>
    let parsed ← ${number} part
    match parsed with
    | none => ok none
    | some (x : ${num}) =>
      let view ← AeneasBorrowedText.borrowOwned x.${rest}
      let b ← AeneasBorrowedText.stripPrefix view ${second}
      match b with
      | none => ok none
      | some part =>
        let parsed ← ${number} part
        match parsed with
        | none => ok none
        | some (y : ${num}) =>
          let view ← AeneasBorrowedText.borrowOwned y.${rest}
          let c ← AeneasBorrowedText.stripPrefix view ${begin}
          match c with
          | none => ok none
          | some part =>
            let text ← AeneasBorrowedText.toOwned part
            let view ← AeneasBorrowedText.borrowOwned text
            let closing ← AeneasBorrowedText.stripPrefix view ${close}
            let (next,more) ←
              match closing with
              | none => ok (text,true)
              | some after => do
                let suffix ← AeneasBorrowedText.toOwned after
                ok (suffix,false)
            ${root}_loop x.${value} y.${value} next (alloc.vec.Vec.new ${saved}) more)`);
}
