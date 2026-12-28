// Join independently replayed source provenance to the scoped Core schedule.
// This diagnostic is not a public Aeneas certificate or a host authorization.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const [llbcFile, sourcePath, targetPath] = process.argv.slice(2);
assert.equal(process.argv.length, 5,
  'usage: aeneas_restore_borrow_match.mjs LLBC REPLAYED_SOURCE_PROVENANCE CORE_BORROW_MATCH');
const bytes = readFileSync(llbcFile);
const source = JSON.parse(readFileSync(sourcePath));
const target = JSON.parse(readFileSync(targetPath));
assert.equal(source.sourceLlbc, createHash('sha256').update(bytes).digest('hex'));
assert.equal(target.sourceSha256, source.sourceLlbc);
assert.equal(target.leanSha256, source.linkedLean);
const translated = JSON.parse(bytes).translated;
assert.deepEqual(translated.target_information.map(target => target.value.target_pointer_size), [8]);
const declarations = llbcDecls(translated.fun_decls).filter(decl => decl?.def_id === source.caller.restore);
assert.equal(declarations.length, 1);
const [restore] = declarations;
assert.deepEqual(llbcPath(restore.item_meta.name).map(part => part.Ident?.[0]), ['todomvc', 'todo', 'restore']);

function flatten(block) {
  return block.statements.flatMap(statement => {
    const { Loop, Switch } = statement.kind;
    return [statement, ...(Loop ? flatten(Loop) : []),
      ...(Switch ? Switch.branches.flatMap(flatten) : [])];
  });
}
const ordered = flatten(restore.body.Structured.body);
const byId = new Map(ordered.map(statement => [statement.id, statement.kind]));
assert.equal(byId.size, ordered.length);
const kind = id => byId.get(id);
const local = place => place.kind.Local;
const type = place => place.ty.Untagged.Scalar.Integer.Unsigned;
const call = id => kind(id).Call;
const assign = id => kind(id).Assign;
const moved = operand => operand.Move;
const copied = operand => operand.Copy[0];

// Recover the source of each of the two distinct usize casts. An earlier
// length or the previous-ID local cannot stand in for either cursor operand.
function cursorAt(value, castSite, copySite) {
  const [widened, { UnaryOp: [cast, from] }] = assign(castSite);
  const [capture, { Use: [copy] }] = assign(copySite);
  assert.deepEqual(cast, { Cast: { Scalar: { Integer: { Unsigned: 'Usize' } } } });
  assert.deepEqual([type(widened), type(capture), type(copied(copy))], ['Usize', 'U32', 'U32']);
  assert.deepEqual([local(value), local(moved(from))], [local(widened), local(capture)]);
  return local(copied(copy));
}
const guard = ordered.filter(st => {
  const compare = st.kind.Assign?.[1]?.BinaryOp;
  return compare?.[0] === 'Lt' && compare[2]?.Move?.kind.Local === local(call(source.vector.length).dest);
});
assert.equal(guard.length, 1);
const guardId = guard[0].id;
const guardCursor = cursorAt(moved(assign(guardId)[1].BinaryOp[1]), 3248, 3247);
const indexCursor = cursorAt(moved(call(source.vector.index).call.args[1]), 3300, 3299);
const [, { BinaryOp: [add, incremented, one] }] = assign(source.cursorIncrement);
assert.deepEqual([guardCursor, indexCursor, local(copied(incremented))], [guardCursor, guardCursor, guardCursor]);
assert.deepEqual(add, { Add: 'Panic' });
assert.deepEqual(one.Const.Untagged.kind, { Integer: { Unsigned: ['U32', '1'] } });

const phases = new Set([
  ...source.reads.map(read => read.id), source.vector.length, source.vector.index,
  source.vector.append, source.cursorIncrement, guardId,
]);
const schedule = ordered.map(statement => statement.id).filter(id => phases.has(id));
const exitRead = source.reads.filter(read =>
  read.id > guardId && read.id < source.vector.index && read.field === 'Snapshot.next_id');
assert.equal(exitRead.length, 1);
const exit = exitRead[0].id;
const continuing = schedule.filter(site => site !== exit);
const [firstId] = source.reads.filter(read => read.field === 'SavedTask.id');
const [rowBound] = source.reads.filter(read => read.id > firstId.id && read.field === 'Snapshot.next_id');
const until = id => continuing.slice(0, continuing.indexOf(id) + 1);
const paths = new Map([
  ['true', until(source.reads[0].id)],
  ['false,true', until(source.reads[1].id)],
  ['false,false,false', schedule.slice(0, schedule.indexOf(exit) + 1)],
  ['false,false,true,false', until(firstId.id)],
  ['false,false,true,true,false', until(rowBound.id)],
  ['false,false,true,true,true,true', until(rowBound.id)],
  ['false,false,true,true,true,false', continuing],
]);
for (const path of target.paths) {
  assert(path.choices.every(choice => typeof choice === 'boolean'));
  const choices = path.choices.join(',');
  const expected = paths.get(choices);
  assert(expected, 'unexpected or duplicate original source path');
  assert.equal(path.continues, expected === continuing);
  assert(path.sites.every(site => Number.isSafeInteger(site.coreBlock) && Number.isSafeInteger(site.coreValue)));
  const sites = path.sites.map(site => site.llbcSite);
  assert.deepEqual(sites, expected);
  paths.delete(choices);
}
assert.equal(paths.size, 0, 'missing original source path');
console.log(JSON.stringify({ source: source.sourceLlbc, lean: target.leanSha256,
  bindings: target.hostBindingsSha256, guardCursor, indexCursor, paths: target.paths }, null, 2));
