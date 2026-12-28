// Check the original typed-host module's unhosted Option<String> discriminant.
// The lookup has a separate proof and authority. The combined module also checks ordered word calls.
import {verifyQuery} from './aeneas_text_query.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkTextPresence} from './aeneas_option_value_checks.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, compact, out] = process.argv.slice(2).map(v => resolve(v));
mkdirSync(out);
const file = name => join(out, name);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
f.receipt.extraction = f.extract('TypedHost', 'TypedSource', join(root, 'tools/typed_host.rs'), false, 'typed_host');
const roots = ['TypedSource.absent'];
function args(stem, flags) {
  return f.exportArgs('TypedHost', roots, stem, flags);
}
f.refused(f.invoke('ordinary','lean',args('plain',[])), 'unsupported option payload type',
  'uncaught exception: ',file('plain'),['.json','.lean']);
f.run('export','lean',args('unit',['--option-values']));
const doc = file('unit.json'), cert = file('unit.lean'), text = read(cert);
const kernel = (key,path) => f.invoke(key,'lean',[...f.kernel,path]);
requireClosedCompletion(kernel('positive',cert),text,'optional String',1);
const raw = load(doc);
assert.deepEqual(raw.functions, [{name:roots[0],parameters:[{option:'string'}],result:'bool',
  body:['match_option',['param',0],['ret',['boolean',true]],['ret',['boolean',false]]]}]);

// Check a coherent change to just the None branch separately from the stale bytes.
const wrong = file('wrong');
mkdirSync(wrong);
const changed = structuredClone(raw);
changed.functions[0].body[2][1][1] = false;
save(join(wrong,'unit.json'),JSON.stringify(changed));
const forged = mutateProgramCertificate(text,0,'.boolean true','.boolean false','["boolean",true]','["boolean",false]');
const coherent = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent',save(join(wrong,'Bytes.lean'),coherent)),
  coherent,'optional String None branch',1,'callee-only');
for (const [key,source,claim] of [['Source',forged,'source_eq0'],['BytesMismatch',text,'json_matches']]) {
  const path = save(join(wrong,key+'.lean'),source);
  falseClaim(kernel(key,path),key,path,claim);
}
const selection = {roots,exports:[{name:'absent',function:0}],boundary:'checked_rust_options'};
const spec = save(file('selection.json'),selection);
const emit = join(bin,'scalar-unit-emit');
const shape = 'expected a direct or conditional scalar Option result';
function reject(key, input, manifest = spec, flags = ['--option-values'], expected = shape) {
  const js = file(key+'.mjs');
  absent(pair(js));
  refusal(f.invoke(key,emit,['aeneas',input,manifest,js,...flags]),key,
    'scalar unit refused: '+expected,pair(js));
}
reject('ordinary-emitter',doc,spec,[],'checked Option inputs require LLBC');
reject('changed-arm',join(wrong,'unit.json'));
reject('text-boundary',doc,save(file('text.json'),{...selection,boundary:'checked_rust_text'}));
for (const [name, edit] of [
  ['bad-type', d => d.parameters[0].option='str'],
  ['payload', d => d.body[3]=['ret',['local',0]]],
  ['changed-selector', d => d.body[1][1]=1],
  ['foreign', d => d.body[3]=['call','TypedSource.query_value',[['local',0]]]],
  ['bad-result', d => d.result='string'],
]) {
  const c = structuredClone(raw);
  edit(c.functions[0]);
  reject(name,save(file(name+'.json'),c));
}

const contracts = new Contracts(out);
const legacy = legacyReference(bin);
const policy = load(join(root,'emitter/src/optional-text-host.json'));
copyFileSync(join(root,'tools/cli_equivalence/optional-platform.mjs'),file('typed-host-platform.mjs'));
const platform = await moduleAt(file('typed-host-platform.mjs'));
platform.install(assert.fail,assert.fail);
const hashes = {};
let expected;
for (const name of ['legacy','readable','ordinary','compact']) {
  const js = file(name+'.mjs');
  if (name==='legacy'||name==='readable') {
    const readable = name==='readable';
    const bindings = save(file(name+'.json'),{...policy,owned_collections:true,
      export_only:['absent'],compact_locals:readable,readable_locals:readable});
    f.run(name,legacy,[file('TypedHost.llbc'),js,bindings]);
  } else {
    const again = file(name+'-repeat.mjs');
    for (const path of [js,again]) {
      absent(pair(path));
      f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,
        ['aeneas',doc,spec,path,'--option-values']);
    }
    matchPair(js,again);
  }
  const surface = await contracts.surface(js,['absent']);
  if (expected) contracts.compare(expected,surface,{absent:'absent'});
  else expected = surface;
  assert.deepEqual(checkTextPresence(await moduleAt(js)), {valid:4,invalid:9,histories:3});
  hashes[name]=pair(js).map(hash);
}
contracts.check();
f.receipt.hashes={...hashes,source:hash(cert),unit:hash(doc)};
f.receipt.query=await verifyQuery(f,out,bin,compact,platform);
f.receipt.complete=true;
f.save();
console.log('Aeneas discriminant, guarded query and combined typed host passed both legacy profiles and both shared profiles.');
