// A bounded, opt-in partial evaluation for a closed Bool -> u32 root.
// Work only on a fresh extraction. Charon is used for declaration identity,
// effects and the bytes of promoted strings. Lean checks both values against
// the original functional definition, independently of the candidate trace.
import { llbcPath, llbcTables } from './llbc.mjs';
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {ownedSequence} from './aeneas_promoted_printer.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {absent, hash, load, read, save} from './cli_parity/checks.mjs';

const ident = name => ({Ident: [name, 0]});
const serial = name => {
  assert.equal(typeof name, 'string');
  assert.match(name, /^[A-Za-z_][A-Za-z_0-9]*$/);
  return name;
};
const word = {Untagged: {Scalar: {Integer: {Unsigned: 'U32'}}}};

// Collect direct calls in source order, including inside the loop. Retain
// the complete source for the kernel. No host or callback is evaluated.
function calls(fn, funs) {
  const result = [];
  function visit(value) {
    if (!value || typeof value !== 'object') return;
    if (Object.hasOwn(value, 'Call')) {
      const {func} = value.Call.call;
      const id = func.Regular.kind.Fun;
      assert(Number.isSafeInteger(id));
      assert.equal(funs[id].def_id, id);
      result.push(funs[id]);
    }
    for (const child of Object.values(value)) visit(child);
  }
  visit(fn.body.Structured.body);
  return result;
}

export function vectorInput(raw, doc) {
  const {source, bytes} = ownedSequence(raw, doc);
  assert(bytes.length <= 8, 'constructor bound');
  const {fun_decls: funs, type_decls: types, trait_decls: traits, crate_name: crate} = llbcTables(doc.translated);
  const named = funs.filter(f => f?.item_meta.is_local && llbcPath(f.item_meta.name).length === 2);
  assert.equal(named.length, 3);
  const name = f => {
    assert(named.includes(f), 'expected a local function');
    const key = serial(llbcPath(f.item_meta.name)[1].Ident[0]);
    assert.deepEqual(llbcPath(f.item_meta.name), [ident(crate), ident(key)]);
    assert(!f.signature.is_unsafe && !f.signature.is_variadic && f.body.Structured);
    return key;
  };
  const roots = named.filter(f => f.item_meta.attr_info.public);
  assert.equal(roots.length, 1);
  const [root] = roots;
  assert.deepEqual(root.signature.inputs, [{Untagged: {Scalar: 'Bool'}}]);
  assert.deepEqual(root.signature.output, word);
  const edges = calls(root, funs);
  assert.equal(edges.length, 4, 'unexpected vector caller');
  const [make, len, index, consume] = edges;
  assert.equal(new Set([name(root), name(make), name(consume)]).size, 3);
  assert.deepEqual(consume.signature.output, word);
  assert.equal(consume.signature.inputs[0].Untagged.Ref[2], 'Shared');
  assert.deepEqual(consume.signature.inputs[1], word);
  assert.equal(consume.signature.inputs.length, 2);
  assert.deepEqual(calls(consume, funs), []);
  function vector(f, method, borrow) {
    const path = llbcPath(f.item_meta.name);
    assert(!f.item_meta.is_local && !f.signature.is_unsafe && !f.signature.is_variadic);
    assert.equal(f.body, 'Opaque');
    assert.deepEqual(path, [ident('alloc'), ident('vec'), path[2], ident(method)]);
    const impl = path[2].Impl;
    if (method === 'index') {
      assert.equal(impl.Trait.is_negative, false);
      const tr = impl.Trait.impl_trait.Untagged.skip_binder;
      assert.deepEqual(llbcPath(traits[tr.id].item_meta.name), ['core', 'ops', 'index', 'Index'].map(ident));
    } else {
      const id = impl.Ty.skip_binder.Untagged.Adt.id;
      assert.deepEqual(llbcPath(types[id].item_meta.name), ['alloc', 'vec', 'Vec'].map(ident));
    }
    const {inputs, output} = f.signature;
    if (borrow) assert.equal(inputs[0].Untagged.Ref[2], borrow);
    else assert.deepEqual(inputs, []);
    const id = (borrow ? inputs[0].Untagged.Ref[1] : output).Untagged.Adt.id;
    assert.deepEqual(llbcPath(types[id].item_meta.name), ['alloc', 'vec', 'Vec'].map(ident));
    return id;
  }
  const construction = calls(make, funs);
  assert.equal(construction.length, 1 + 2 * bytes.length);
  const id = vector(construction[0], 'new');
  assert.equal(vector(len, 'len', 'Shared'), id);
  assert.equal(vector(index, 'index', 'Shared'), id);
  for (const i of bytes.keys()) {
    // ownedSequence checks the shared borrow, trait and move of each from call.
    assert.equal(construction[1 + 2 * i].item_meta.name.Untagged.elem.Ident[0], 'from');
    assert.equal(vector(construction[2 + 2 * i], 'push', 'Mut'), id);
  }
  const bound = bindBorrowedText(source);
  assert.equal(bound.split(':= AeneasBorrowedText.toOwned').length, 2);
  assert.doesNotMatch(bound, /^(?:axiom|opaque|unsafe|sorry)\b/m);
  return {bound, bytes, entry: name(root), make: name(make), consume: name(consume)};
}

// These names are generated by the pinned frontend in an isolated directory.
const start = `import Bound
import AeneasVectorAppend
import AeneasCalls
open Aeneas Aeneas.Std AeneasScalar
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
set_option Aeneas.customDoElab false
namespace AeneasCallsArtifact
theorem add_direct (x y : U32) : x + y = UScalar.tryMk .U32 (x.val + y.val) := rfl
`;
function reduction({entry, make, consume, bytes}) {
  const append = `  rw [AeneasVectorAppend.push_bounded _ _ (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]; scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
`;
  return `  simp only [VectorSource.${entry}, VectorSource.${make},
    VectorSource.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    AeneasBorrowedText.toOwned_literal, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
${append.repeat(bytes.length)}  simp only [VectorSource.${entry}_loop]
  cases p
  all_goals
    iterate ${bytes.length + 1}
      rw [loop.eq_def]
      simp [add_direct, UScalar.tryMk, UScalar.tryMkOpt, VectorSource.${entry}_loop.body,
        Aeneas.Std.lift, alloc.vec.Vec.len, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, VectorSource.${consume}]
`;
}
function discover(input) {
  return start + `def reachesWord (r : Result U32) : Prop := ∃ n : U32, r = .ok n
theorem total (p : Bool) : reachesWord (VectorSource.${input.entry} p) := by
${reduction(input)}    trace_state
    exact ⟨_, rfl⟩
#print axioms total
end AeneasCallsArtifact
`;
}

// A printed goal supplies an untrusted candidate. Both cases must still
// reduce in the final certificate, including if the answers coincide.
function answers(result) {
  requireLeanSuccess(result, 'total', "'AeneasCallsArtifact.total' depends on axioms:");
  const rows = [...result.stdout.matchAll(/^case (false|true)\n⊢ reachesWord \(Result\.ok (\d+)#u32\)$/gm)];
  assert.deepEqual(rows.map(r => r[1]), ['false', 'true']);
  return rows.map(r => {
    const n = Number(r[2]);
    assert(Number.isSafeInteger(n) && n >= 0 && n <= 0xffff_ffff);
    return n;
  });
}
function program(name, [no, yes]) {
  return `def program : Tree := .branch (.atom (.param 0))
  (.ret (.literal ${yes})) (.ret (.literal ${no}))
def document : String := documentMany [("${name}", [.bool], .u32, program)]
`;
}
function certificate(input, [no, yes]) {
  const name = 'VectorSource.' + input.entry;
  return start + `theorem observed (p : Bool) :
    ${name} p = .ok (if p then ${yes}#u32 else ${no}#u32) := by
${reduction(input)}#print axioms observed
${program(name, [no, yes])}noncomputable def calls : CallResolver := fun key => fun xs =>
  if key = "${name}" then
    match xs with
    | [.boolean p] => do return .uint (← ${name} p)
    | _ => .fail .undef
  else .fail .undef
theorem callee_eq0 (p : Bool) :
    calls "${name}" [.boolean p] = (do return Value.uint (← ${name} p)) := by
  rfl
#print axioms callee_eq0
theorem source_eq0 (p : Bool) :
    evalCalls calls [.boolean p] [] program = (do return Value.uint (← ${name} p)) := by
  rw [observed]
  simp only [bind_tc_eq, pure_tc_eq, Aeneas.Std.bind_ok]
  cases p <;> simp [program, evalCalls, evalCondition, evalExpr, UScalar.eq_equiv, U32.ofNatCore_val_eq]
#print axioms source_eq0
theorem json_matches : document = include_str "unit.json" := by
  simp only [document, documentMany, declarationJSON, List.map, encodeScalar, program, encode, encodeExpr, encodeCondition]
  rfl
end AeneasCallsArtifact
#print axioms AeneasCallsArtifact.json_matches
`;
}

// The ordinary scalar reader receives only the fixed-width tree after
// the proof. The bounded vector and every usize operation disappear here.
export function certify(f, dir) {
  const file = n => join(dir, n);
  const input = vectorInput(read(file('Raw.lean')), load(file('Bound.llbc')));
  const source = save(file('Bound.lean'), input.bound);
  const compiled = file('Bound.olean');
  absent([compiled, file('unit.json'), file('Unit.lean')]);
  const {flags} = target64(f, file, 'Bound');
  const original = [hash(source), hash(file('Bound.llbc'))];
  f.run('source', 'lean', [...f.kernel, '-o', compiled, source]);
  assert.deepEqual([hash(source), hash(file('Bound.llbc'))], original);
  const paths = ['Raw.lean', 'Bound.llbc', 'Bound.lean', 'Bound.olean', 'header.json'];
  const digests = () => paths.map(p => hash(file(p)));
  const before = digests();
  const root = 'VectorSource.' + input.entry;
  const probe = save(file('Probe.lean'), discover(input));
  const values = answers(f.invoke('total', 'lean', [...f.kernel, probe]));
  const script = save(file('Write.lean'), start + program(root, values) +
    '#eval IO.println document\nend AeneasCallsArtifact\n');
  const json = f.run('serialize', 'lean', [...f.kernel, script]).trimEnd();
  assert.equal(JSON.parse(json).functions[0].name, root);
  const doc = save(file('unit.json'), json);
  const proof = certificate(input, values);
  const cert = save(file('Unit.lean'), proof);
  const checked = f.invoke('positive', 'lean', [...f.kernel, cert]);
  requireClosedCompletion(checked, proof, 'private vector', 1);
  assert.match(checked.stdout, /^'AeneasCallsArtifact\.observed' depends on axioms: \[propext, Classical.choice, Quot.sound\]$/m);
  assert.deepEqual(digests(), before);
  return {root, values, doc, proof, entry: input.entry, flags};
}
