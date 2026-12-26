// Operational provenance for the unchanged mount-to-restore edge and the
// live projection schedule. The LLBC and Lean artifacts retain their own gates.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const [llbc, linked, rustPath, targetPath, ownedDocument] = process.argv.slice(2);
assert.equal(process.argv.length, 7,
  'usage: aeneas_todo_wire_restore_provenance.mjs LLBC LINKED_DIRECTORY RUST SOURCE_TARGET OWNED_RESTORE');
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const target = json(targetPath);
const rust = readFileSync(rustPath);
const input = readFileSync(llbc);
const source = readFileSync(join(linked, 'TodoDomLinked.lean'));
const compiled = readFileSync(join(linked, 'TodoDomLinked.olean'));

assert.equal(target.module_name, 'TodoDomLinked');
assert.equal(target.pointer_bytes, 8);
assert.equal(target.lean_pointer_bits, 64);
assert.deepEqual([input.length, sha(input)], [target.llbc_bytes, target.llbc_sha256]);
assert.deepEqual([source.length, sha(source)], [target.lean_bytes, target.lean_sha256]);

const parsed = JSON.parse(input);
assert.equal(parsed.charon_version, '0.1.343');
assert.equal(parsed.has_errors, false);
const translation = parsed.translated;
assert.equal(translation.preset, 'Aeneas');
assert.equal(translation.target_information.length, 1);
assert.deepEqual([translation.target_information[0].key, translation.target_information[0].value.target_pointer_size],
  [target.target_key, target.pointer_bytes]);

const name = declaration => llbcPath(declaration.item_meta.name).map(part => part.Ident?.[0]).join('::');
function unique(items, predicate) {
  const matches = items.filter(item => item && predicate(item));
  assert.equal(matches.length, 1, 'expected a unique extracted declaration or statement');
  return matches[0];
}
const pick = (items, expected) => unique(items, item => name(item) === expected);
const nominal = place => place.ty.Untagged.Adt?.id;
function shared(place, expected) {
  const [, referent, mutability] = place.ty.Untagged.Ref;
  assert.deepEqual([referent.Untagged.Adt.id, mutability], [expected, 'Shared']);
}
function statements(block, path = []) {
  return block.statements.flatMap((statement, index) => {
    const here = [...path, index];
    const { Switch, Loop } = statement.kind;
    return [{ statement, path: here },
      ...(Switch ? Switch.branches.flatMap((branch, arm) => statements(branch, [...here, 'branch', arm])) : []),
      ...(Loop ? statements(Loop, [...here, 'loop']) : [])];
  });
}
const body = decl => decl.body.Structured.body;
const site = (rows, id) => unique(rows, row => row.statement.id === id);
const data = row => row.statement.span.Untagged.data;
const call = row => row.statement.kind.Call;
const targetId = row => call(row)?.call.func.Regular?.kind.Fun;
const local = place => place.kind.Local;
const copy = rvalue => rvalue.Use?.[0].Copy?.[0];

function check(translated) {
  const types = llbcDecls(translated.type_decls);
  const funcs = llbcDecls(translated.fun_decls);
  const snapshot = pick(types, 'todomvc::todo::Snapshot');
  const savedTask = pick(types, 'todomvc::todo::SavedTask');
  const mount = pick(funcs, 'todomvc::mount');
  const restore = pick(funcs, 'todomvc::todo::restore');
  const reader = pick(funcs, 'todomvc::dom_read_json');
  const model = pick(types, 'todomvc::todo::Model');
  const byId = new Map(funcs.filter(Boolean).map(item => [item.def_id, item]));
  const fromMount = statements(body(mount));
  const read = unique(fromMount, row => targetId(row) === reader.def_id);
  const restoreCall = unique(fromMount, row => targetId(row) === restore.def_id);
  assert.deepEqual([read.statement.id, restoreCall.statement.id], [1156, 1180]);
  assert.deepEqual(call(read).dest.ty, reader.signature.output);
  assert.equal(nominal(call(restoreCall).dest), model.def_id);
  const option = call(read).dest.ty.Untagged.Adt;
  assert.equal(option.generics.types[0].Untagged.Adt.id, snapshot.def_id);
  const some = site(fromMount, 1167);
  const [payload, moved] = some.statement.kind.Assign;
  const [wrapped, field] = moved.Use[0].Move.kind.Projection;
  assert.deepEqual([wrapped, field], [call(read).dest, { Field: [1, 0] }]);
  assert.equal(nominal(payload), snapshot.def_id);
  const [firstLoan, initialBorrow] = site(fromMount, 1170).statement.kind.Assign;
  const [callLoan, reborrow] = site(fromMount, 1171).statement.kind.Assign;
  shared(firstLoan, snapshot.def_id);
  shared(callLoan, snapshot.def_id);
  assert.deepEqual(initialBorrow.Ref.place, payload);
  assert.deepEqual(reborrow.Ref.place.kind.Projection, [firstLoan, 'Deref']);
  assert.deepEqual(call(restoreCall).call.args, [{ Move: callLoan }]);
  assert.deepEqual(restoreCall.path.slice(0, -1), some.path.slice(0, -1));
  const switchRow = fromMount.find(row => row.path.length === 1 && row.path[0] === some.path[0]);
  const selected = switchRow.statement.kind.Switch;
  assert.deepEqual(selected.data.scrutinee.Discriminant, call(read).dest);
  const someTag = selected.data.branches.find(([, arm]) => arm === some.path[2]);
  assert.deepEqual(someTag[0].Untagged.kind.Discriminant, [option, 1]);

  const rows = statements(body(restore));
  const receiverTypes = new Map([[snapshot.def_id, snapshot], [savedTask.def_id, savedTask]]);
  const reads = rows.flatMap(row => {
    const assign = row.statement.kind.Assign;
    if (!assign) return [];
    const [destination, rvalue] = assign;
    const projection = (copy(rvalue) ?? rvalue.Ref?.place)?.kind.Projection;
    if (!projection) return [];
    const [base, field] = projection;
    const layout = receiverTypes.get(nominal(base));
    if (!layout) return [];
    assert.equal(field.Field[0], null);
    const member = layout.kind.Struct[field.Field[1]];
    const [receiver, dereference] = base.kind.Projection;
    shared(receiver, layout.def_id);
    assert.equal(dereference, 'Deref');
    return [{ id: row.statement.id, path: row.path, line: data(row).beg.line,
      field: `${layout.item_meta.name.Untagged.elem.Ident[0]}.${member.name}`,
      receiver: local(receiver), destination: local(destination) }];
  });
  assert.deepEqual(reads.map(({ id, field, receiver }) => [id, field, receiver]), [
    [3207, 'Snapshot.version', 1], [3222, 'Snapshot.next_id', 1],
    [3252, 'Snapshot.tasks', 1], [3274, 'Snapshot.next_id', 1],
    [3296, 'Snapshot.tasks', 1], [3320, 'SavedTask.title', 15],
    [3351, 'SavedTask.id', 15], [3362, 'SavedTask.id', 15], [3364, 'Snapshot.next_id', 1],
    [3401, 'SavedTask.id', 15], [3403, 'SavedTask.completed', 15], [3456, 'SavedTask.id', 15],
  ]);
  const len = site(rows, 3262), index = site(rows, 3311), append = site(rows, 3451), increment = site(rows, 3459);
  const vec = snapshot.kind.Struct[2].ty.Untagged.Adt.id;
  for (const [row, id, method] of [[len, 159, 'len'], [index, 170, 'index'], [append, 156, 'push']]) {
    assert.equal(targetId(row), id);
    const [allocation, module, implementation, callName] = llbcPath(byId.get(id).item_meta.name);
    assert.deepEqual([allocation.Ident, module.Ident, callName.Ident], [['alloc', 0], ['vec', 0], [method, 0]]);
    if (method === 'index') {
      const trait = implementation.Impl.Trait;
      assert.equal(trait.impl_id, 33);
      assert.equal(trait.impl_trait.Untagged.skip_binder.generics.types[0].Untagged.Adt.id, vec);
    } else {
      assert.equal(implementation.Impl.Ty.skip_binder.Untagged.Adt.id, vec);
    }
  }
  const bySite = new Map(reads.map(read => [read.id, read]));
  assert.equal(local(call(len).call.args[0].Move), bySite.get(3252).destination);
  assert.equal(local(call(index).call.args[0].Move), bySite.get(3296).destination);
  shared(call(index).dest, savedTask.def_id);
  const indexedLoan = site(rows, 3314);
  const [rowLoan, borrowedRow] = indexedLoan.statement.kind.Assign;
  shared(rowLoan, savedTask.def_id);
  assert.deepEqual(borrowedRow.Ref.place.kind.Projection, [call(index).dest, 'Deref']);
  assert.equal(local(rowLoan), bySite.get(3320).receiver);
  assert.equal(increment.statement.kind.Assign[1].BinaryOp[0].Add, 'Panic');
  assert.deepEqual(append.path.slice(0, -1), increment.path.slice(0, -1));
  assert(append.path.at(-1) < bySite.get(3456).path.at(-1) && bySite.get(3456).path.at(-1) < increment.path.at(-1));
  assert.equal(bySite.get(3274).path.at(-2), 1, 'final next ID read must remain in the loop exit branch');
  return { caller: { mount: mount.def_id, read: reader.def_id, readSite: read.statement.id,
    restore: restore.def_id, callSite: restoreCall.statement.id, someArm: some.path.slice(0, -1),
    snapshot: snapshot.def_id, row: savedTask.def_id, model: model.def_id },
    reads, vector: { length: len.statement.id, index: index.statement.id, rowLoan: indexedLoan.statement.id,
      append: append.statement.id },
    cursorIncrement: increment.statement.id };
}

const facts = check(translation);
const wrongReader = structuredClone(translation);
const wrongMount = pick(llbcDecls(wrongReader.fun_decls), 'todomvc::mount');
call(site(statements(body(wrongMount)), facts.caller.readSite)).call.func.Regular.kind.Fun = facts.caller.restore;
assert.throws(() => check(wrongReader), /expected a unique extracted declaration or statement/);
const wrongRecord = structuredClone(translation);
const changedField = site(statements(body(pick(llbcDecls(wrongRecord.fun_decls), 'todomvc::todo::restore'))), 3207);
const projection = copy(changedField.statement.kind.Assign[1]).kind.Projection;
projection[0].ty.Untagged.Adt.id = facts.caller.row;
assert.throws(() => check(wrongRecord), /Expected values to be strictly deep-equal/);
const wrongOrder = structuredClone(translation);
const changedRestore = pick(llbcDecls(wrongOrder.fun_decls), 'todomvc::todo::restore');
const loop = site(statements(body(changedRestore)), 3468).statement.kind.Loop.statements;
const lateId = loop.findIndex(statement => statement.id === 3456);
const advancePosition = loop.findIndex(statement => statement.id === 3459);
[loop[lateId], loop[advancePosition]] = [loop[advancePosition], loop[lateId]];
assert.throws(() => check(wrongOrder), /append\.path/);

const ownedBytes = readFileSync(ownedDocument);
const owned = JSON.parse(ownedBytes).private_aeneas_result;
assert.deepEqual(owned.source_target, target);
const loopName = 'TodoMvcModel.todo.restore_loop';
const ownedRestore = unique(owned.functions, fn => fn.name === 'TodoMvcModel.todo.restore');
const ownedLoop = unique(owned.functions, fn => fn.name === loopName);
function terms(node, tag) {
  if (!Array.isArray(node)) return [];
  return [...(node[0] === tag ? [node] : []), ...node.flatMap(child => terms(child, tag))];
}
const loopCall = unique(terms(ownedRestore.body, 'call'), term => term[1] === loopName);
const captures = loopCall[2].slice(1, 3);
assert.deepEqual(captures, [['field', 0, 1, ['param', 0]], ['field', 0, 2, ['param', 0]]]);
const advance = unique(terms(ownedLoop.body, 'bind'), term => term[2][0] === 'add');
assert.deepEqual(advance[2], ['add', ['local', 1], ['literal', 1]]);
assert.deepEqual(advance[3][0], 'continue');
assert.deepEqual(advance[3][1].at(-1), ['field', 1, 0, ['local', 6]]);

console.log(JSON.stringify({ sourceLlbc: sha(input), sourceRust: sha(rust), linkedLean: sha(source),
  linkedObject: sha(compiled), ...facts,
  owned: { document: sha(ownedBytes), captures, advance: advance[2], previousId: advance[3][1].at(-1) },
  controls: ['unrelated caller', 'forged nominal projection', 'ID read moved across checked increment'] }, null, 2));
