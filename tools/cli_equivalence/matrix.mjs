// Keep the production workload independent of the compiler. Replay each old
// command from the joined audit, including every previously successful one.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {hash,load,root,save} from '../cli_parity/checks.mjs';

import {publicRequests} from './public.mjs';

const usage = 'usage: llbc-emit-js-shared INPUT.llbc OUTPUT.mjs BINDINGS.json [--with INPUT.llbc OUTPUT.mjs] [--host-bindings POLICY.json [--wire-views --external-views | --checked-options] | --owned-payloads | --live-payloads]';
const noTable = 'unapproved external host table';
const badExport = 'invalid or duplicate JS export';
const refused = {
  nested:'unsupported shared record layout',
  subtraction:'add-only profile refuses non-add operation',
  closure:'explicit checked host authority required',
  'invalid-default':usage,
  duplicate:badExport, invalid:badExport,
  empty:'empty or duplicate export_only selection',
  broken:'shared bindings JSON: EOF while parsing an object at line 1 column 1',
  malformed:'LLBC JSON: EOF while parsing an object at line 1 column 1',
  'wrong-version':'unexpected Charon format',
  'reference-core':'unknown LLBC record identity',
  'signed-core':'legacy scalar Core supports only u32/bool/unit',
};
for (const width of ['host','wasm32']) refused['unsigned-'+width] = 'unsupported shared public signature';
for (const name of ['todo','todo_json_fixture']) for (let i=4;i<8;i++) {
  refused[name+'-'+i]='expected a single owned module without add-only or hybrid options';
}
const invalidHosts = ['state-absent','state-scalar','state-missing','wrong-timer','missing-import','wrong-type'];
for (const id of invalidHosts) refused[id]=noTable;

export const external = policy=>['--host-bindings',policy,'--wire-views','--external-views'];
export function matrix({inputs,strict,extra,dir,work}) {
  const report = load(join(strict,'report.json'));
  const file = name => name.startsWith('inputs/') ? join(inputs,name.slice(7))
    : name.startsWith('manifests/') || name.endsWith('.llbc') ? join(strict,name) : join(root,name);
  const config = (id,data)=>save(join(dir,'requests',id+'.json'),data);
  const empty = config('no-hosts',{imports:{},host_signatures:{}});
  const todo = external(empty);
  const requests = [];
  for (const [label,entry] of Object.entries(report.runs)) {
    if (entry.command!=='llbc-emit-js'||entry.arguments[0]==='--shared') continue;
    const id = label.replace(/^legacy\//,'');
    const [source,,request,...args] = entry.arguments;
    const bindings = file(request);
    const row = {id,source:file(source),bindings,args,legacy:entry.refused,reason:refused[id],
      reference:entry.outputs,flags:[]};
    // The frozen reference predates the more specific legacy scalar diagnostic.
    if (id==='signed-core') row.legacy='add_i32: scalar Core supports only u8/u32/usize/bool/unit';
    // ...and u8 exports: it still refuses the fixture at its first function, `byte`.
    if (id==='unsigned-host'||id==='unsigned-wasm32') row.legacy='byte: public inputs must be u32, i32, f64 or bool';
    if (entry.refused) assert(row.reason,'missing expected production refusal for '+id);
    if (id==='host') row.flags=['--host-bindings',join(root,'counter-host-bindings.json')];
    if (id==='original'||id==='revised') row.flags=external(bindings);
    if (/^todo(?:_json_fixture)?(?:-\d)?$/.test(id)) row.flags=todo;
    if (['payload_enum','result_try','try_from_enum','try_from_enum_compact'].includes(id)) {
      row.flags=['--owned-payloads'];
    }
    if (invalidHosts.includes(id)) row.flags=external(bindings);
    if (id.startsWith('typed_host-')) {
      row.flags=['--host-bindings',join(root,'emitter/src/optional-text-host.json'),'--checked-options'];
    }
    if (id.startsWith('host_callbacks-')) {
      row.flags=['--host-bindings',join(root,'emitter/NAMED-CALLBACK-HOSTS.json'),'--named-callbacks'];
    }
    if (id==='partial') {
      row.reason='missing public selection';
      row.invalid='legacy silently drops the missing root';
    }
    if (id==='keywords') row.invalid='TS1359 in legacy declarations';
    requests.push(row);
  }
  assert.equal(requests.length,89,'review any change in the joined legacy inventory');
  requests.push(...publicRequests({inputs,dir,work}));
  // The public build uses this map even for modules with no relevant
  // counter entries. The original adapter audit used projected variants.
  const common = join(root,'bindings.json');
  const compact = config('compact',{readable_locals:true,compact_locals:true});
  const readable = join(extra,'readable.json');
  const extraInput = name=>join(extra,name+'.llbc');
  const input = name=>join(inputs,name+'.llbc');
  for (const [id,source,bindings] of [
    ['checked_add',input('checked_add'),common], ['byte_index',input('index-host'),common],
    ['guard-default',input('guard_order'),common], ['guard-readable',input('guard_order'),readable],
    ['guard-compact',input('guard_order'),compact], ['scanner-default',input('scanner-host'),common],
    ['numeric_enum-compact',input('numeric_enum'),compact],
    ['record_keyword',extraInput('record_keyword'),config('record_keyword',{owned_collections:true,export_only:['keywords']})],
    ['comparison-write',extraInput('comparison-write'),readable], ['guard-body-use',extraInput('guard-body-use'),readable],
  ]) requests.push({id,source,bindings});
  const dom=join(inputs,'revised/dom-bindings.json');
  const wrong=load(dom);
  wrong.host_signatures.dom_hash[1]='bool';
  requests.push({id:'wrong-dom-signature',source:input('revised/todo-dom'),bindings:config('wrong-dom',wrong),
    flags:external(dom),legacy:'hash: host signature disagrees with checked bindings for "dom_hash"',
    reason:'production bindings disagree with external authority'});
  for (const [name,legacy,reason] of [
    ['unsupported','rotate: unsupported integer method "rotate_left"','scalar Core requires local normal callees'],
    ['unsupported_match','signed_match: public inputs must be u32, i32, f64 or bool','record/scalar frontend refuses reference or unsupported type'],
    ['owned_drop','trait implementations are outside the owned collection subset','scalar Core refuses statement/effect'],
    // Extracted from the pinned reference tree, whose result_unwrap.rs still calls `unwrap`.
    ['result_unwrap','force: foreign Rust call "unwrap"','scalar Core refuses generic calls'],
  ]) requests.push({id:name,source:extraInput(name),bindings:name==='owned_drop'?join(root,'todo-bindings.json'):common,legacy,reason});
  assert.equal(new Set(requests.map(r=>r.id)).size,requests.length);
  for (const row of requests) {
    assert(!row.reason||row.legacy||row.gap||row.invalid,row.id);
    row.input=hash(row.source);
    row.table=hash(row.bindings);
  }
  return requests;
}
