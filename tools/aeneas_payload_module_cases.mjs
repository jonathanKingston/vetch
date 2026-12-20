// Run the single-export oracles against one actual module, then pass
// outputs across its public boundary without projecting or copying them.
import * as shape from './aeneas_word_outputs_cases.mjs';
import * as event from './aeneas_nested_outputs_cases.mjs';
import {borrowed, mapped} from './aeneas_tagged_reads_cases.mjs';
import * as pair from './aeneas_payload_pairs_cases.mjs';
import * as score from './aeneas_nested_reads_cases.mjs';
import * as tag from './aeneas_payload_records_cases.mjs';
import * as size from './aeneas_payload_observers_cases.mjs';

const groups = [shape,event,borrowed,pair,score,tag,size,mapped];
export const names = groups.map(m => m.names[0]);
export const commands = groups.flatMap(m => m.inputs.map(args => m.names[0]+' '+args.join(' ')));
export const expected = {valid:1747, panics:65, invalid:347, histories:47, stops:843, crossCalls:6};

function same(actual, wanted) {
  if (!Object.is(actual, wanted)) throw Error('payload module got '+actual+' expected '+wanted);
}

export function check(api, native) {
  same(Object.keys(api).sort().join(), [...names].sort().join());
  const rows = native.trimEnd().split('\n');
  same(rows.length, commands.length);
  const counts = {valid:0, panics:0, invalid:0, histories:0, stops:0, crossCalls:0};
  let start = 0;
  for (const group of groups) {
    const [name] = group.names;
    const end = start + group.inputs.length;
    const checks = group.check({[name]:api[name]}, rows.slice(start,end).join('\n')+'\n');
    same(Object.keys(checks).sort().join(), Object.keys(group.expected).sort().join());
    for (const [key, n] of Object.entries(group.expected)) same(checks[key],n);
    for (const key of ['valid','panics','invalid','histories']) counts[key] += checks[key] ?? 0;
    counts.stops += checks.cuts ?? checks.stops ?? 0;
    start = end;
  }
  same(start, rows.length);
  const roundtrip = (actual,wanted) => { same(actual,wanted); counts.crossCalls++; };
  const a = api.shape(0,3,0), b = api.tag(5,1,7);
  roundtrip(api.perimeter(b.shape), api.tagged_size(5,1,7));
  roundtrip(api.perimeter(api.reshape(a)),6);
  roundtrip(api.pair(a,a),6);
  roundtrip(api.pair(api.reshape(b.shape),a),15);
  roundtrip(api.score(api.event(0,0,4,false)),9);
  const e = api.event(0,0,1,true);
  e._0 = a;
  a._0 = 19;
  roundtrip(api.score(e),19);
  return counts;
}

export function lateInvalid(api, legacy) {
  for (const group of [borrowed,pair,score,mapped]) group.lateInvalid(api,legacy);
}
