import assert from 'node:assert/strict';
import {requireCheckerMismatch} from './aeneas_checker_mismatch.mjs';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {profileCases} from './aeneas_scanner_controls.mjs';
import {requireScannerSourceForgery} from './aeneas_scanner_certificate.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, load, pair, read, root, save} from './cli_parity/checks.mjs';
import {requireLeanSuccess, requireLeanRejection} from './lean_rejection.mjs';

// Every proof still gets its own exact bytes and kernel invocation. Share the
// compiled generator and quote the parsed tree once within each certificate.
export function boundedDriver(f, label, namespace, proof, js, {direct=false, selection='selection.json'}={}) {
  // A proof must never replace its extracted model, even on a case-insensitive volume.
  absent([proof]);
  return f.invoke(label, 'lean', [...f.kernel, '--run', join(root,'proof/RunValidateAeneasJs.lean'),
    '--reflect-program', ...(direct ? ['--direct-kernel'] : []), namespace, proof,
    'SourceUnit','SourceUnit.lean','unit.json',selection,'unit.mjs','unit.mjs',js,js]);
}

// The parse equality must succeed even for a refuted translation claim.
export function requireBoundedParse(result, source, namespace, js) {
  const lines = source.split('\n');
  for (const line of [
    'theorem bytes_match0 : javascript0 = include_str ' + JSON.stringify(js) + ' := by rfl',
    'theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl',
    'def modules : List (String × List Char) := [("unit.mjs", characters0)]',
    'def program : Program := [("unit.mjs", jsCoreModule! javascript0)]',
    '#print axioms ' + namespace + '.parses',
  ]) assert(lines.includes(line), js + ': missing ' + line);
  assert(source.includes('theorem parses : parseProgramChars modules = some program :=\n  by check_js_parse\n'));
  const prefix = "'" + namespace + ".parses' ";
  assert.deepEqual(result.stdout.split('\n').filter(line => line.startsWith(prefix)),
    [prefix + 'depends on axioms: [propext, Classical.choice, Quot.sound]']);
}

// Reuse every strict source provenance mutation in the original 64-bit suite.
// Flip a 32-bit header in the other direction to avoid a no-op negative.
export function checkRejections(f,out,emitter,doc,spec,width,index) {
  const unit = load(doc), manifest = load(spec), alt = width === 32 ? 64 : 32;
  const mode = '--bounded-byte-slices'+width;
  const msg = w => w === 32 ? 'bounded byte slices require a 32-bit source and 64-bit Lean'
    : 'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths';
  function mutateWord(d,m) {
    const x = JSON.parse(m.source_artifacts.llbc);
    x.translated.target_information[0].value.target_pointer_size = alt/8;
    const s = JSON.stringify(x);
    m.source_artifacts.llbc = s;
    d.source_target.llbc_bytes = Buffer.byteLength(s);
    d.source_target.llbc_sha256 = createHash('sha256').update(s).digest('hex');
  }
  const cases = profileCases().map(({name,mutate,diagnostic}) => {
    if (name === 'null-header') diagnostic = 'pointer-aware Aeneas requires source_target';
    if (name === 'rust32-on-lean64') mutate = d => { d.source_target.pointer_bytes = alt/8; };
    if (name === 'source-target32') mutate = mutateWord;
    if (diagnostic === msg(64)) diagnostic = msg(width);
    return [name,diagnostic,mutate];
  });
  cases.push(
    ['wrong-width', msg(alt), null, ['--bounded-byte-slices'+alt]],
    ['bad-boundary','bounded byte slices require the checked scalar boundary',(_d,m) => { m.boundary = 'checked_rust_options'; }],
    ['extra-flag','usage: scalar-unit-emit',null,[mode,'--checked-byte-reads']],
    ['duplicate','usage: scalar-unit-emit',null,[mode,'--reuse-byte-guards','--reuse-byte-guards']]);
  if (width === 32) cases.push(['no-mode',msg(64),null,[]]);
  if (index) {
    const untrusted = d => { d.functions[0].body[2][1] = ['byte_slice_len',['param',0]]; };
    cases.push(['length-origin-reuse','UnsupportedSignature',untrusted,[mode,'--reuse-byte-guards']],
      ['length-origin','UnsupportedSignature',untrusted],
      ['usize-param','public Aeneas usize/slice results are outside current admission',d => {
        d.functions[0].parameters[1] = 'usize';
        d.functions[0].body[2][1] = ['param',1];
      }],
      ['usize-add','incompatible checked arithmetic operands',d => {
        d.functions[0].body = ['bind','usize',['ret',['cast','usize',['param',1]]],
          ['bind','usize',['add',['local',0],['local',0]],
            ['bind','u8',['byte_slice_get',['param',0],['local',1]],['ret',['cast','u32',['local',2]]]]]];
      }]);
  }
  for (const [name,reason,edit,flags=[mode]] of cases) {
    const dir = join(out,'bad-'+name);
    mkdirSync(dir);
    const d = structuredClone(unit), m = structuredClone(manifest);
    if (edit) {
      edit(d,m);
      assert.notDeepEqual([d,m],[unit,manifest],name);
    } else assert.notDeepEqual(flags,[mode]);
    const js = join(dir,'refused.mjs');
    const args = ['aeneas',save(join(dir,'doc.json'),d),save(join(dir,'spec.json'),m),js,...flags];
    absent(pair(js));
    const r = f.invoke('refuse-'+name,emitter,args);
    const diagnostic = 'scalar unit refused: '+reason;
    requireLeanRejection(r,name+'\n'+r.stdout+r.stderr,diagnostic);
    if (name === 'usize-add') assert.equal(r.stderr,diagnostic+'\n');
    assert.equal(r.stdout,'');
    assert(r.stderr.startsWith(diagnostic),name);
    absent(pair(js));
  }
  assert.equal(cases.length,25+Number(width === 32)+(index ? 4 : 0));
  return cases.length;
}

// The new document has a well-typed program and a consistent byte witness.
// It must fail specifically at the original source equation.
export function checkClaims(f,out,index,unit,certificate) {
  const dir = join(out,'claims');
  mkdirSync(dir);
  const original = read(certificate);
  const edit = index
    ? [0,'(.param 1)','(.literal ⟨0, by decide⟩)','["param",1]','["literal",0]']
    : [1,'(.byteLiteral ⟨10, by decide⟩)','(.byteLiteral ⟨11, by decide⟩)','["byte_literal",10]','["byte_literal",11]'];
  const changed = mutateProgramCertificate(original,...edit);
  const document = read(unit);
  assert.equal(document.split(edit[3]).length,2);
  save(join(dir,'unit.json'),document.replace(edit[3],edit[4]));
  const kernel = (label,path) => f.invoke(label,'lean',[...f.kernel,path]);
  const stale = save(join(dir,'Stale.lean'),original);
  falseClaim(kernel('stale',stale),'stale document',stale,'json_matches');
  const bytes = withoutSourceProofs(changed);
  const coherent = save(join(dir,'Coherent.lean'),bytes);
  requireClosedCompletion(kernel('coherent',coherent),bytes,'consistent altered document',index ? 1 : 2,'callee-only');
  const forged = save(join(dir,'Forged.lean'),changed);
  const result = kernel('forged',forged);
  if (index) falseClaim(result,'wrong offset',forged,'source_eq0');
  else requireScannerSourceForgery(result,changed,forged);
}

// These edits parse and elaborate. Require the kernel to reject the
// symbolic export or checker equality, exactly as for the compact scanner.
export function checkEdits(f,out,name,js,...additional) {
  const source = read(join(out,js));
  const edits = name === 'read_byte' ? [
    ['$s6_value >= $s4_argument.length','$s6_value > $s4_argument.length'],
    ['$s4_argument[$s6_value]','$s4_argument[0]'],
  ] : [
    ['$K >= $J.length','$K > $J.length'],
    ['$K >= $J.length','$F >= $J.length'],
    ['$J[$K]','$J[$F]'],
    ['if ($K >= $J.length) {\n\t\t\tthrow new Error("Rust panic");','if ($K >= $J.length) {\n\t\t\treturn [$E, $F];'],
  ];
  edits.push(...additional);
  for (const [i,[old,value]] of edits.entries()) {
    assert.equal(source.split(old).length,2);
    const file = 'edit'+i+'.mjs';
    save(join(out,file),source.replace(old,value));
    const cert = join(out,'Edit'+i+'.lean');
    const driver = boundedDriver(f,'edit-driver-'+i,'Edit',cert,file,{direct:true});
    requireLeanSuccess(driver,file,'Aeneas exports certified: 1 ('+name+'); not certified: 0.');
    const result = f.invoke('edit-kernel-'+i,'lean',[...f.kernel,cert]);
    // A literal index in place of the running offset also fails symbolic execution.
    const computation = name === 'read_byte' && i === 1 ? '[.bytes, .u32]' : undefined;
    const proof = read(cert);
    requireCheckerMismatch(result,'altered '+file,cert,proof,0,name,computation);
    requireBoundedParse(result,proof,'Edit',file);
  }
}

// These edits leave both original source certificates and the statements
// computing the two offsets intact. Each changes only an exit assignment.
export function checkMixedExits(f,out) {
  const selection = load(join(out,'selection.json'));
  const source = read(join(out,'compact.mjs'));
  const edits = [
    ['guard_order','$R = $U;\n\t\t\tbreak','$R = $S;\n\t\t\tbreak'],
    ['other_slice','$7 = $13;\n\t\t\tbreak','$7 = $7;\n\t\t\tbreak'],
  ];
  for (const [i,[name,from,to]] of edits.entries()) {
    assert.equal(source.split(from).length,2);
    const label = 'exit-'+i;
    const file = label+'.mjs';
    save(join(out,file),source.replace(from,to));
    const target = {name,function:i};
    assert.deepEqual(selection.exports[i],target);
    const spec = save(join(out,label+'.json'),{...selection,exports:[target]});
    const cert = join(out,'Exit'+i+'.lean');
    const driver = boundedDriver(f,label+'-driver','ExitCheck',cert,file,{direct:true,selection:spec});
    requireLeanSuccess(driver,file,'Aeneas exports certified: 1 ('+name+'); not certified: 0.');
    const result = f.invoke(label+'-kernel','lean',[...f.kernel,cert],undefined,out,300_000);
    const proof = read(cert);
    requireCheckerMismatch(result,'altered '+file,cert,proof,i,name);
    requireBoundedParse(result,proof,'ExitCheck',file);
  }
}


// Scalar companions cannot turn this into a general scalar mode or expose a
// private callee. Every refusal must precede both artifact writes.
export function checkMixedBoundary(f,out,commands,unit,manifest) {
  const doc = load(unit), selection = load(manifest);
  const scope = 'expected bounded byte-slice functions';
  const cases = [
    ['hidden',scope,(_d,m)=>{m.exports = m.exports.slice(2);}],
    ['only-scalars',scope,(d,m)=>{
      m.roots = m.roots.slice(2);
      m.exports = m.exports.slice(2).map(({name},i)=>({name,function:i}));
      d.functions = d.functions.slice(2,4);
    }],
    ['private','export must refer to a selected root',(_d,m)=>{m.exports[0].function=m.roots.length;}],
    ['word','public Aeneas usize/slice results are outside current admission',d=>{
      Object.assign(d.functions[2],{parameters:['usize'],result:'usize',body:['ret',['param',0]]});
    }],
  ];
  for (const [key,reason,change] of cases) {
    const d = structuredClone(doc), m = structuredClone(selection);
    change(d,m);
    assert.notDeepEqual([d,m],[doc,selection]);
    const files = [save(join(out,key+'-unit.json'),d),save(join(out,key+'-spec.json'),m)];
    for (const [i,command] of commands.entries()) {
      const label = 'refuse-'+key+'-'+i;
      const js = join(out,label+'.mjs');
      absent(pair(js));
      const result = f.invoke(label,command,['aeneas',...files,js,'--bounded-byte-slices64']);
      const diagnostic = 'scalar unit refused: '+reason;
      requireLeanRejection(result,label,diagnostic);
      assert.equal(result.stdout,'');
      assert.equal(result.stderr,diagnostic+'\n');
      absent(pair(js));
    }
  }
  return cases.length * commands.length;
}
