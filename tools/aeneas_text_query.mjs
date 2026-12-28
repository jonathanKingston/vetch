// The original crate also has a hosted root. Reuse its exact LLBC and
// extracted Lean from the presence check, with a separate proof and authority.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {verifyHostedValues} from './aeneas_hosted_values.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {checkOptionalQuery} from './aeneas_option_value_checks.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts, absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

export async function verifyQuery(f, out, bin, compact, platform) {
  const file = name => join(out, name);
  const {artifacts, header, llbc, flags} = target64(f,file,'TypedHost');
  const module = 'TypedSource', roots = [module+'.find'];
  const site = module+'.query_value';
  const hosts = save(file('query-hosts.json'),[{name:site,symbol:'query_value'}]);
  const grant = ['--host-declarations',hosts];
  const mode = '--host-optional-text';
  const args = (key,options) => f.exportArgs('TypedHost',roots,key,[...flags,...options]);
  for (const [key,options,expected] of [
    ['generic-host',grant,'unsupported option payload type'],
    ['missing-host',[mode],'optional text queries require one authorized host declaration'],
  ]) {
    f.refused(f.invoke(key,'lean',args(key,options)),expected,'uncaught exception: ',file(key),['.json','.lean']);
  }
  f.run('query-export','lean',args('query',[mode,...grant]));
  const doc = file('query.json'), cert = file('query.lean'), text = read(cert), raw = load(doc);
  assert.deepEqual(raw.source_target,header);
  assert.deepEqual(raw.hosts,[{name:site,symbol:'query_value',parameters:['u32'],result:{option:'string'}}]);
  const kernel = (name,path) => f.invoke('query-'+name,'lean',[...f.kernel,path]);
  const positive = kernel('positive',cert);
  requireClosedCompletion(positive,text,'guarded optional query',1);
  for (const claim of ['source_eq0','callee_eq0','json_matches']) {
    const ledger = positive.stdout.split('\n').find(line => line.startsWith("'AeneasCallsArtifact."+claim+"' depends on axioms: "));
    assert(ledger,claim);
    const expected = ['propext','Classical.choice','Quot.sound'];
    if (claim!=='json_matches') expected.push(site);
    assert.deepEqual(ledger.split('[')[1].split(']')[0].split(', ').sort(),expected.sort(),claim);
  }
  const badResolver = replaceUnique(text,'← _root_.TypedSource.find p0)\n  | _, _ =>',
    '← _root_.TypedSource.find 0#u32)\n  | _, _ =>','wrong caller decoder');
  const broken = save(file('WrongCallee.lean'),badResolver);
  falseClaim(kernel('WrongCallee',broken),'WrongCallee',broken,'callee_eq0');
  const dir = file('wrong-query');
  mkdirSync(dir);
  const changed = structuredClone(raw);
  const reply = changed.functions[0].body[3][3][1][1];
  assert.deepEqual(reply,['local',0]);
  reply[1]=1;
  save(join(dir,'query.json'),JSON.stringify(changed));
  const forged = mutateProgramCertificate(text,0,'.local 0','.local 1','["local",0]','["local",1]');
  const bytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel('Coherent',save(join(dir,'Coherent.lean'),bytes)),bytes,'query bytes',1,'callee-only');
  for (const [key,source,claim] of [['WrongReply',forged,'source_eq0'],['Stale',text,'json_matches']]) {
    const path = save(join(dir,key+'.lean'),source);
    falseClaim(kernel(key,path),key,path,claim);
  }

  const selection = {roots,exports:[{name:'find',function:0}],boundary:'checked_rust_options',source_artifacts:artifacts};
  const policy = join(root,'emitter/src/optional-text-host.json');
  const spec = save(file('query-selection.json'),selection);
  const emit = join(bin,'scalar-unit-emit');
  const options = ['--host-bindings',policy,mode];
  const shape = 'expected a guarded u32 query returning nested optional text';
  const origin = 'optional query does not match the original Rust declarations';
  function reject(key, input, expected = shape, manifest = spec, argv = options) {
    const js = file('query-'+key+'.mjs');
    absent(pair(js));
    refusal(f.invoke('query-'+key,emit,['aeneas',input,manifest,js,...argv]),key,
      'scalar unit refused: '+expected,pair(js));
  }
  reject('no-profile',doc,'checked Option inputs require LLBC',spec,options.slice(0,2));
  reject('bad-local',join(dir,'query.json'));
  reject('bad-table',doc,'unreviewed optional text host table',spec,
    ['--host-bindings',save(file('changed-policy.json'),read(policy).replace('typed-host-platform','foreign')),mode]);
  for (const [key,patch,why] of [
    ['boundaries',{boundary:'checked_rust_text'},'expected ordered optional query roots'],
    ['missing-source',{source_artifacts:undefined},'optional query requires source_artifacts'],
    ['stale-source',{source_artifacts:{...artifacts,lean_module:artifacts.lean_module+' '}},'Aeneas source artifact byte binding mismatch'],
  ]) reject(key,doc,why,save(file('query-'+key+'.json'),{...selection,...patch}));
  for (const [key,edit,why] of [
    ['substitute',d=>d.hosts[0].symbol='mark',origin],
    ['parameters',d=>d.hosts[0].parameters[0]='bool'],
    ['reply',d=>d.hosts[0].result='string'],
    ['extra',d=>d.hosts.push(d.hosts[0])],
    ['callee',d=>d.functions[0].body[3][2][1]='TypedSource.mark'],
    ['return',d=>d.functions[0].result={option:'string'}],
    ['argument',d=>d.functions[0].body[3][2][2][0]=['literal',0]],
    ['unwrapped',d=>d.functions[0].body[3][3][1]=['local',0]],
    ['inverted',d=>d.functions[0].body[1][0]='different'],
  ]) {
    const copy = structuredClone(raw);
    edit(copy);
    reject(key,save(file('query-'+key+'.json'),copy),why);
  }
  const modified = replaceUnique(artifacts.lean_module,'axiom query_value : Std.U32 → Result (Option String)',
    'axiom query_value : Std.U32 → Result String','host signature');
  const source = save(file('wrong-host.lean'),modified);
  const other = structuredClone(raw);
  other.source_target.lean_sha256=hash(source);
  other.source_target.lean_bytes=Buffer.byteLength(modified);
  reject('coherent-source',save(file('coherent-source.json'),other),origin,save(file('coherent-manifest.json'),
    {...selection,source_artifacts:{...artifacts,lean_module:modified}}));

  const folder = file('query-contracts');
  mkdirSync(folder);
  const contracts = new Contracts(folder);
  const hashes = {unit:hash(doc),certificate:hash(cert),policy:hash(policy)};
  let expected;
  for(const name of ['legacy','readable','ordinary','compact']) {
    const js=file('query-'+name+'.mjs');
    if(name==='legacy'||name==='readable') {
      const readable=name==='readable';
      const config=save(file('query-'+name+'.json'),{...load(policy),owned_collections:true,
        export_only:['find'],compact_locals:readable,readable_locals:readable});
      f.run('query-'+name,legacyReference(bin),[llbc,js,config]);
    } else {
      const repeat=file('query-'+name+'-repeat.mjs');
      for (const path of [js,repeat]) {
        absent(pair(path));
        f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,['aeneas',doc,spec,path,...options]);
      }
      matchPair(js,repeat);
    }
    const surface=await contracts.surface(js,['find']);
    if (expected) contracts.compare(expected,surface,{find:'find'});
    else expected=surface;
    assert.deepEqual(checkOptionalQuery(await moduleAt(js),platform),{invalid:9,calls:7});
    hashes[name]=pair(js).map(hash);
  }
  contracts.check();
  f.receipt.all=await verifyHostedValues(f,out,bin,compact,platform,{artifacts,header,llbc,flags});
  return hashes;
}
