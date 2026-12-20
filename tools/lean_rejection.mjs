// Backported from PR44 (f613c31b5f5c7b116d7bc648f018a2f0bbd62f15),
// tightened for the first27+32 batch: exact exit1 and shared Python consumers.
// A failed process is evidence only when it reports the intended rejection,
// rather than failing to start, being stopped, or exhausting resources.
import assert from 'node:assert/strict';
const fatal = new RegExp([
  'maximum\\s+(?:number of heartbeats|recursion depth|memory)',
  'heartbeats?[^\\n]*(?:exhaust|limit|has been reached)',
  'out[\\s-]+of[\\s-]+memory',
  'memory\\s+(?:allocation|limit)|(?:failed|unable) to allocate|allocation\\s+(?:failed|failure|error)|bad_alloc',
  'stack\\s+(?:overflow|exhaust)|overflowed (?:its|the) stack|excessively deep recursion|recursion limit|excessive\\s+memory|resource temporarily unavailable',
  'interrupted|(?:deterministic|\\(deterministic\\))\\s+timeout|timed out|timeout exceeded|time limit exceeded',
  '\\b(?:killed|segmentation fault|bus error|illegal instruction|aborted)\\b',
  'panicked at|internal\\s+(?:compiler|lean)\\s+error',
  // Captured focused03 Lean runtime fault. Require its diagnostic/backtrace
  // context, not an ordinary Rust panic or a source goal mentioning Array.get!.
  '(?:^|[\\r\\n])Error: index out of bounds\\r?\\nbacktrace:[\\s\\S]*?\\blibleanshared\\.(?:dylib|so)\\b[^\\r\\n]*\\blean_array_get_panic\\b',
  // The reserved root dummy is an elaborator failure, including after the
  // exporter-admission adapter removes its one allowed exception marker.
  '(?:^|[\\r\\n])(?:[^\\r\\n]*\\.lean:\\d+:\\d+:\\s*)?(?:error:\\s*)?Unknown constant `_inhabitedExprDummy`(?=[\\r\\n]|$)',
  'failed to (?:start|spawn|execute|load|initialize|open)|cannot (?:execute|load|open)|unable to (?:load|open)',
  'permission denied|no such file or directory|unknown (?:module prefix|package)|object file[^\\n]*(?:does not exist|not found)',
  'incompatible[^\\n]*(?:olean|version)|invalid (?:header|object file)|fatal error|uncaught exception',
].join('|'), 'i');
export function requireLeanRejection(result, label = 'Lean certificate', diagnostic) {
  assert(result && typeof result === 'object', `${label}: missing process result`);
  assert.equal(result.error, undefined, `${label}: process failed to start`);
  assert.equal(result.signal, null, `${label}: process was terminated by a signal`);
  assert.equal(result.status, 1, `${label}: expected normal checking/refusal exit1`);
  assert.equal(typeof result.stdout, 'string', `${label}: stdout must be captured text`);
  assert.equal(typeof result.stderr, 'string', `${label}: stderr must be captured text`);
  assert.doesNotMatch(result.stdout + '\n' + result.stderr, fatal,
    `${label}: process/resource failure is not semantic rejection`);
  if (diagnostic === undefined) {
    assert.match(result.stdout + result.stderr, /error:/, `${label}: no Lean checking error`);
  } else {
    assert(typeof diagnostic === 'string' && diagnostic.length > 0, `${label}: invalid expected diagnostic`);
    assert(result.stderr.includes(diagnostic), `${label}: expected refusal diagnostic missing from stderr`);
  }
  return result.stdout + result.stderr;
}

// This is deliberately separate from both normal checking and generic diagnostic
// mode. Only these captured Aeneas exporter admission exceptions may lose their
// leading exception marker; every remaining fatal/resource message is checked.
export function requireAeneasExporterRejection(result,label,reason) {
  assert(reason && typeof reason==='object',label+': missing exporter reason');
  const marker='uncaught exception: ';
  let expected;let exact=false;
  switch(reason.kind){
    case 'unsupported-functional-effect': expected='unsupported functional operation/effect: ';break;
    case 'functional-vector': {
      assert.deepEqual(Reflect.ownKeys(reason).sort(),['kind','reason'],label+': invalid vector refusal reason');
      const diagnostics={parameters:'functional vector parameters require a separate decoder',element:'unsupported functional vector element type',operations:'functional string/vector operations require separate lowering'};
      assert(Object.hasOwn(diagnostics,reason.reason),label+': unknown vector refusal reason');
      assert.equal(result?.stdout,'',label+': vector admission capture requires empty stdout');
      expected=diagnostics[reason.reason];exact=true;break;
    }
    case 'functional-enum': {
      assert.deepEqual(Reflect.ownKeys(reason).sort(),['kind','reason'],label+': invalid enum refusal reason');
      const diagnostics={parameters:'functional enum parameters require a separate decoder',observer:'functional enum requires a closed U32 discriminant observer'};
      assert(Object.hasOwn(diagnostics,reason.reason),label+': unknown enum refusal reason');
      assert.equal(result?.stdout,'',label+': enum admission capture requires empty stdout');
      expected=diagnostics[reason.reason];exact=true;break;
    }
    case 'source-no-unfolding':
      assert.deepEqual(Reflect.ownKeys(reason),['kind'],label+': invalid unfolding refusal reason');
      assert.equal(result?.stdout,'',label+': unfolding admission capture requires empty stdout');
      expected='source has no unfolding theorem';exact=true;break;

    case 'unsupported-u64': expected='unsupported scalar signature: Aeneas.Std.U64';exact=true;break;
    case 'unsupported-nominal-u64': expected='unsupported or erased nominal functional type: Aeneas.Std.U64';exact=true;break;
    // u64 is admitted now; u128 is the live control for an unsupported width.
    case 'unsupported-nominal-u128': expected='unsupported or erased nominal functional type: Aeneas.Std.U128';exact=true;break;
    case 'foreign-record': expected='record is outside selected source module';exact=true;break;
    case 'nominal-trait-metadata': {
      const diagnostics={'missing-table':'nominal metadata requires trait implementation table','unknown-self':'nominal metadata unknown trait type identity','malformed-self-id':'nominal metadata malformed nominal trait identity','opaque-self':'nominal metadata opaque trait Self may cover selected record','generic-alias':'nominal metadata generic trait alias may cover selected record','generic-local':'nominal metadata generic local trait may cover selected record','unknown-trait':'nominal metadata unknown implemented trait identity','duplicate-impl':'nominal metadata duplicate trait implementation identity','mixed-kind':'nominal metadata trait type must have one tag','duplicate-source-id':'duplicate nominal source type ID',depth:'nominal metadata trait type depth exceeded',builtin:'nominal metadata unknown builtin trait type'};
      assert(Object.hasOwn(diagnostics,reason.reason),label+': unknown nominal trait metadata reason');
      expected=diagnostics[reason.reason];exact=true;break;
    }
    case 'nominal-metadata': {
      const diagnostics={version:'nominal metadata version mismatch',crate:'nominal metadata crate/preset mismatch',duplicate:'duplicate nominal metadata type','unknown-id':'unknown nominal source type ID','rust-path':'nominal metadata Rust path mismatch','module-name':'nominal metadata module/name mismatch'};
      assert(Object.hasOwn(diagnostics,reason.reason),label+': unknown nominal metadata reason');
      expected=diagnostics[reason.reason];exact=true;break;
    }
    case 'checked-arithmetic-u32': expected='checked arithmetic is currently limited to u32';exact=true;break;
    case 'shift-u32': expected='shifts are currently limited to u32';exact=true;break;
    case 'unsupported-matcher-shape': expected='unsupported scalar matcher shape';exact=true;break;
    case 'public-product-signature': expected='public product signatures are outside current admission';exact=true;break;
    case 'signed-store':
      assert.deepEqual(Reflect.ownKeys(reason),['kind'],label+': invalid signed store refusal reason');
      assert.equal(result?.stdout,'',label+': signed store refusal requires captured empty stdout');
      expected='expected a direct replacement of one signed i32 field';exact=true;break;
    case 'option-parameter': expected='Aeneas option parameters are outside current admission';exact=true;break;
    case 'nominal-unit-alias':
      assert.equal(result?.stdout,'',label+': registered alias refusal requires captured empty stdout');
      expected='nominal metadata does not describe a monomorphic Unit alias';exact=true;break;
    case 'erased-nominal':
    case 'foreign-source-callee':
    case 'unknown-constant':
      assert(typeof reason.declaration==='string'&&/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(reason.declaration),label+': invalid expected declaration');
      if(reason.kind==='foreign-source-callee')expected='callee is outside selected source module: '+reason.declaration;
      else if(reason.kind==='erased-nominal')expected='unsupported or erased nominal functional type: '+reason.declaration;
      else expected='Unknown constant '+String.fromCharCode(96)+reason.declaration+String.fromCharCode(96);
      exact=true;break;
    default: assert.fail(label+': unknown exporter admission reason');
  }
  assert(result&&typeof result.stderr==='string',label+': exporter stderr must be captured text');
  if(exact) assert(result.stderr===marker+expected+'\n'||result.stderr===marker+expected,label+': unexpected exporter exception');
  else assert(result.stderr.startsWith(marker+expected)&&result.stderr.slice((marker+expected).length).trim().length>0,label+': unexpected exporter exception');
  const checked={...result,stderr:result.stderr.slice(marker.length)};
  requireLeanRejection(checked,label,expected);
  return result.stdout+result.stderr;
}
export function requireKernelFalseClaim(result,label) {
  const diagnostic=requireLeanRejection(result,label);
  assert.match(diagnostic,/Tactic [\x60'"]rfl[\x60'"] failed|type mismatch|Tactic [\x60'"]apply[\x60'"] failed: could not unify the conclusion of the term/i,label+': no equality/type-checking failure for the false claim');
  return diagnostic;
}

// A positive control must not hide a resource/internal failure behind exit0.
// Generic commands have artifact/row checks at their callers, not proof ledgers.
export function requireProcessSuccess(result,label='command') {
  assert(result && typeof result==='object',label+': missing process result');
  assert.equal(result.error,undefined,label+': process failed to start');
  assert.equal(result.signal,null,label+': process was terminated by a signal');
  assert.equal(result.status,0,label+': expected normal successful exit0');
  assert.equal(typeof result.stdout,'string',label+': stdout must be captured text');
  assert.equal(typeof result.stderr,'string',label+': stderr must be captured text');
  assert.doesNotMatch(result.stdout+'\n'+result.stderr,fatal,label+': process/resource failure is not proof success');
  return result.stdout+result.stderr;
}
export function requireLeanSuccess(result,label='Lean positive control',completion) {
  requireProcessSuccess(result,label);
  assert(typeof completion==='string'&&completion.length>0,label+': final completion ledger required');
  assert(result.stdout.includes(completion),label+': final completion ledger missing');
  assert.doesNotMatch(result.stdout+'\n'+result.stderr,/\bsorryAx\b/,label+': incomplete proof contains sorryAx');
  return result.stdout+result.stderr;
}
