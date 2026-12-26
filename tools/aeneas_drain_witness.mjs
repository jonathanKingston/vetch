// Derive and replay the canonical functional-source plan, then require the
// existing LLBC witness independently for live caller effects.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 8,
  'usage: aeneas_drain_witness.mjs LEAN LEAN_PATH_FILE CHECKED_TODODOM LLBC BINDINGS PROVENANCE_CHECKER');
const [lean, importsFile, browser, llbc, bindings, checker] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-drain-witness-'));
const file = name => join(out, name);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const stamp = path => {
  const bytes = readFileSync(path);
  return {sha256:createHash('sha256').update(bytes).digest('hex'),bytes:bytes.length};
};
const leanSource = join(browser, 'TodoDom.lean');
const leanObject = join(browser, 'TodoDom.olean');
const accepted = json(join(browser,'accepted.json'));
const generation = join(browser,'input-manifest.json');
assert.equal(stamp(generation).sha256,accepted.manifest);
assert.equal(json(generation).input,stamp(llbc).sha256);
assert.equal(accepted.complete,true);
assert.equal(stamp(leanSource).sha256,accepted.generated);
assert.equal(stamp(leanObject).sha256,accepted.objects.TodoDom);
const table = json(bindings);
assert.deepEqual(table.imports.dom_unlisten,['./dom-checked.mjs','dom_unlisten']);
assert.deepEqual(table.host_signatures.dom_unlisten,[['u32'],'unit']);
const artifacts = {lean:stamp(leanSource),leanObject:stamp(leanObject),llbc:stamp(llbc),bindings:stamp(bindings)};
writeFileSync(file('artifacts.json'),JSON.stringify(artifacts));
const driver = join(root,'tools/fixtures/AeneasDrainWitnessReplay.lean');
const report = {complete:false,artifacts,generation:stamp(generation),driver:stamp(driver),checker:stamp(checker),checks:[]};
const baseEnv = {
  ...process.env,
  LEAN_PATH:[out,browser,read(importsFile).trim()].join(delimiter),
  AENEAS_DRAIN_ARTIFACTS:file('artifacts.json'),
  AENEAS_DRAIN_WITNESS:file('witness.json'),
};

function invoke(label, command, args, extra = {}) {
  const result = spawnSync(command,args,{cwd:out,env:{...baseEnv,...extra},encoding:'utf8',timeout:30000});
  writeFileSync(file(label+'.stdout'),result.stdout ?? '');
  writeFileSync(file(label+'.stderr'),result.stderr ?? '');
  report.checks.push({label,args,status:result.status,signal:result.signal,error:result.error?.message});
  writeFileSync(file('report.json'),JSON.stringify(report,null,2)+'\n');
  return result;
}
function kernel(label, source, compile = false, extra = {}) {
  const dest = file(source.split('/').at(-1));
  writeFileSync(dest,read(join(root,source)));
  const args = ['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
  if (compile) args.push('-o',dest.replace(/\.lean$/,'.olean'));
  args.push(dest);
  return invoke(label,lean,args,extra);
}
function checkProvenance(label, witness = file('witness.json'), input = llbc, hostTable = bindings) {
  return invoke(label,checker,[witness,leanSource,leanObject,input,hostTable]);
}
function ensureRefusal(label, result, reason) {
  const diagnostic = result.stderr?.includes(reason) ? reason : undefined;
  assert(requireLeanRejection(result,label,diagnostic).includes(reason), label + ': wrong refusal');
}
requireProcessSuccess(kernel('binding','proof/AeneasVectorRemoveBinding.lean',true),'canonical Vec binding');
requireProcessSuccess(kernel('extractor','proof/AeneasDrainWitness.lean',true),'split drain source extractor');
requireLeanSuccess(kernel('actual-equations','tools/fixtures/AeneasTodoUnmount.lean',true),
  'pinned unmount equations','Checked original Vec::remove and dom_unlisten opacity');
const source = 'tools/fixtures/AeneasDrainWitnessReplay.lean';
const checked = 'Checked actual Aeneas drain source, loop, body, and authorized removed-row host';
requireLeanSuccess(kernel('emit',source,false,{AENEAS_DRAIN_MODE:'emit'}),'emit actual drain witness',checked);
requireLeanSuccess(kernel('replay',source,false,{AENEAS_DRAIN_MODE:'check'}),'replay exact drain witness bytes',checked);
const witnessed = json(file('witness.json'));
const provenanceRun = checkProvenance('provenance');
requireProcessSuccess(provenanceRun,'supplemental LLBC live effects');
const provenance = JSON.parse(provenanceRun.stdout);
assert.equal(provenance.witness_sha256,stamp(file('witness.json')).sha256);
writeFileSync(file('live-provenance.json'),JSON.stringify(provenance,null,2)+'\n');

ensureRefusal('wrong source host',kernel('host-swap',source,false,{AENEAS_DRAIN_MODE:'swapped-host'}),
  'drain consumer must call the original authorized host');
const wrongField = {...witnessed,vectorField:0};
writeFileSync(file('wrong-field.json'),JSON.stringify(wrongField));
ensureRefusal('wrong witness field',kernel('wrong-witness-field',source,false,{
  AENEAS_DRAIN_MODE:'check',AENEAS_DRAIN_WITNESS:file('wrong-field.json'),
}),'Aeneas drain witness differs from exact checked bytes');
ensureRefusal('wrong provenance field',checkProvenance('wrong-live-field',file('wrong-field.json')),
  'Aeneas drain fields disagree with the checked LLBC live provenance');
writeFileSync(file('reformatted.json'),JSON.stringify(witnessed,null,2));
ensureRefusal('reformatted witness',kernel('reformatted',source,false,{
  AENEAS_DRAIN_MODE:'check',AENEAS_DRAIN_WITNESS:file('reformatted.json'),
}),'Aeneas drain witness differs from exact checked bytes');

const modified = json(llbc);
const originalRoot = llbcDecls(modified.translated.fun_decls).find(
  declaration => declaration?.item_meta.name.Untagged.elem?.Ident?.[0] === 'unmount');
function site(node, id) {
  if (!node || typeof node !== 'object') return undefined;
  if (node.id === id && node.kind?.Call) return node;
  for (const child of Object.values(node)) {
    const found = site(child,id);
    if (found) return found;
  }
}
const remove = site(originalRoot.body.Structured,1895);
const index = remove.kind.Call.call.args[1].Const.Untagged.kind.Integer.Unsigned;
assert.deepEqual(index,['Usize','0']);
index[1]='1';
writeFileSync(file('nonzero.llbc'),JSON.stringify(modified));
ensureRefusal('altered LLBC bytes',checkProvenance('llbc-byte-mutation',file('witness.json'),file('nonzero.llbc')),
  'drain LLBC bytes differ from the source witness');
const restamped = {...artifacts,llbc:stamp(file('nonzero.llbc'))};
writeFileSync(file('altered-artifacts.json'),JSON.stringify(restamped));
requireLeanSuccess(kernel('emit-with-restamped-llbc',source,false,{
  AENEAS_DRAIN_MODE:'emit',AENEAS_DRAIN_ARTIFACTS:file('altered-artifacts.json'),
  AENEAS_DRAIN_WITNESS:file('restamped.json'),
}),'functional source still has the same checked shape',checked);
ensureRefusal('authenticated nonzero LLBC removal',
  checkProvenance('llbc-source-mutation',file('restamped.json'),file('nonzero.llbc')),
  'external removal requires the original closed while/remove body');

report.complete = true;
report.witness = stamp(file('witness.json'));
report.provenance = stamp(file('live-provenance.json'));
report.scope = 'Exact functional source shape plus supplemental LLBC live-effect provenance. No public admission or code generation.';
writeFileSync(file('report.json'),JSON.stringify(report,null,2)+'\n');
console.log('Checked Aeneas drain witness, exact replay, and supplemental LLBC live provenance.');
console.log(out);
