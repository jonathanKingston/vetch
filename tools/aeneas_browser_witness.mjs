// Shared by the retained browser differential and the reviewed positional
// compiler. Both paths must check the same source, roles, bytes and mutations.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {delimiter, join} from 'node:path';
import { parseChecked, project, repair } from './aeneas_callback_projection.mjs';
import { specializePatterns, repairLiterals } from './aeneas_text_specialization.mjs';
import { omitUnreferencedCallbacks } from './aeneas_private_callbacks.mjs';
import { normalizeLoops } from './aeneas_loop_exits.mjs';
import {requireKernelFalseClaim, requireLeanSuccess} from './lean_rejection.mjs';

export function browserWitness({original, out, root, full, bundle, lean, run, env}) {
  const file = name => join(out,name);
  const read = path => readFileSync(path);
  const stamp = path => createHash('sha256').update(read(path)).digest('hex');
  const write = (path,data) => writeFileSync(path,data,{flag:'wx'});
  const {edits,...sites} = parseChecked(read(file('named.json')));
  write(file('sites.json'),JSON.stringify(sites));
  const patterns = parseChecked(read(file('patterns.json')));
  let declarationSelection;
  function normalize(authority) {
    const input = parseChecked(project(original,edits));
    const counts = specializePatterns(input.translated,authority);
    const expected = {prefix:16,split:2,replace:1,suffix:1};
    for (const [role,n] of Object.entries(expected)) assert.equal(counts[authority.roles[role]],n);
    assert.deepEqual(normalizeLoops(input.translated),{outer:1,returns:2,joins:1});
    if (full) {
      const roots = ['mount','unmount',...sites.sites.map(site=>site.name.at(-1))];
      const declarations = JSON.stringify(input.translated.fun_decls);
      const omitted = omitUnreferencedCallbacks(original,input,roots);
      assert.equal(JSON.stringify(input.translated.fun_decls),declarations);
      const selection = {roots,omitted,slots:input.translated.fun_decls.length};
      if (declarationSelection) assert.deepEqual(selection,declarationSelection);
      declarationSelection = selection;
    }
    return JSON.stringify(input);
  }
  const missing = structuredClone(patterns);
  missing.sites.pop();
  assert.throws(()=>normalize(missing),/unwitnessed pattern instance/);
  const changed = structuredClone(patterns);
  changed.sites[0].call.generics.regions[0].Body = 2**31;
  assert.throws(()=>normalize(changed),/unwitnessed pattern instance/);
  const projection = normalize(patterns);
  assert.equal(normalize(patterns),projection);
  if (full) {
    // The original graph has priority over all preprocessing. A new edge
    // from even one retained declaration must stop both projections.
    const captured = structuredClone(original);
    const id = sites.sites[0].target;
    const body = captured.translated.fun_decls[id].Ok.body.Structured.body;
    const edge = body.statements.find(s=>Number.isSafeInteger(s.kind.Call?.call.func.Regular?.kind.Fun));
    assert(edge,'expected a direct call in the checked handler');
    edge.kind.Call.call.func.Regular.kind.Fun = declarationSelection.omitted[0];
    assert.throws(()=>omitUnreferencedCallbacks(captured,parseChecked(projection),declarationSelection.roots),
      /possible reference to private callback/);
    write(file('declaration-selection.json'),JSON.stringify(declarationSelection));
  }
  const input = file('todo-dom.llbc');
  write(input,projection);

  function generate(label) {
    const dir = file(label);
    mkdirSync(dir);
    const result = run(label,dir,join(bundle,'aeneas'),['-backend','lean',input,
      '-namespace','TodoMvcModel','-dest',dir,'-no-progress-bar']);
    assert.doesNotMatch(result.stderr+result.stdout,/partial file|ignoring the body|could not translate/i);
    const raw = read(join(dir,'Todo-dom.lean')).toString();
    assert.doesNotMatch(raw,/\bsorry(?:Ax)?\b|\badmit\b|^axiom json\./m);
    for (const role of ['json.encode','json.decode','mount','unmount',...sites.sites.map(s=>s.name.at(-1))]) {
      assert.equal(raw.split('\ndef '+role+' ').length,2,'missing defined source '+role);
    }
    return raw;
  }
  const raw = generate('first');
  assert.equal(generate('repeat'),raw);
  const text = repairLiterals(repair(raw,original),original);
  const flags = ['-j1','-M8192','-DElab.async=false','-DwarningAsError=true'];
  function compile(label,dir,src) {
    write(join(dir,'TodoDom.lean'),src);
    run(label,dir,lean,[...flags,'-o','TodoDom.olean','TodoDom.lean']);
  }
  compile('compiled',out,text);
  const artifacts = [input,file('TodoDom.lean'),file('TodoDom.olean'),file('sites.json')];
  const baseline = artifacts.map(stamp);
  const check = (label,module,dir=out,extra={},negative=false) => run(label,dir,lean,
    [...flags,'--root='+join(root,'proof'),
      ...(!negative && ['AeneasNamedCallbacks','AeneasStorageWitness'].includes(module)
        ? ['-o',join(dir,module+'.olean')] : []),
      join(root,'proof',module+'.lean')],
    {LEAN_PATH:[dir,env.LEAN_PATH].filter(Boolean).join(delimiter), ...extra},negative);
  check('control','StructuredLoopExits');
  if (full) {
    const selection = check('selection','AeneasCallbackSelection');
    for (const name of ['preserve','lostEdge']) {
      requireLeanSuccess(selection,'selection',"'AeneasCallbackSelection."+name+"' does not depend on any axioms");
    }
  }
  requireLeanSuccess(check('json','AeneasStorageWitness'),'json','checked JSON source, loop bodies and 34 escape pairs');
  requireLeanSuccess(check('storage','AeneasStorageCallers'),'storage','checked storage source, loop bodies and 34 escape pairs');
  requireLeanSuccess(check('mount','AeneasNamedCallbacks',out,{AENEAS_NAMED_SITES:file('sites.json')}),
    'mount','ordered callback source, forwarders, targets and bytes checked');
  requireLeanSuccess(check('actions','AeneasBrowserActions'),'actions','checked revised callback action equations');
  const namedObject = file('AeneasNamedCallbacks.olean');
  const namedHash = stamp(namedObject);
  const rolesCheck = (label,extra={},negative=false) => check(label,'AeneasBrowserRoles',out,
    {AENEAS_NAMED_SITES:file('sites.json'),...extra},negative);
  const extracted = rolesCheck('extract-roles');
  requireLeanSuccess(extracted,'extract roles','application-roles {');
  const roleLine = /^application-roles (\{[^\n]*\})\n$/.exec(extracted.stdout);
  assert(roleLine);
  const roles = file('roles.json');
  write(roles,roleLine[1]);
  const roleHash = stamp(roles);
  requireLeanSuccess(rolesCheck('roles',{AENEAS_APP_ROLES:roles}),'roles','checked application role bytes');
  const changedRole = parseChecked(read(roles));
  assert.equal(changedRole.handlers[4].flag,true);
  changedRole.handlers[4].flag = false;
  for (const [label,bytes] of [['wrong-focus',JSON.stringify(changedRole)],['role-space',roleLine[1]+' ']]) {
    const path = file(label+'.json');
    write(path,bytes);
    const rejection = requireKernelFalseClaim(rolesCheck(label,{AENEAS_APP_ROLES:path},true),label);
    assert.match(rejection,/AeneasBrowserRoles\.lean:\d+:\d+: error:.*rfl/);
  }
  const teardown = check('unmount','AeneasOrderedRemoval');
  requireLeanSuccess(teardown,'unmount','ordered-removal {');
  const line = /^ordered-removal (\{[^\n]*\})\n$/.exec(teardown.stdout);
  assert(line);
  write(file('schedule.json'),line[1]);
  const scheduleHash = stamp(file('schedule.json'));
  requireLeanSuccess(check('schedule','AeneasOrderedRemoval',out,{ORDERED_REMOVAL_WITNESS:file('schedule.json')}),
    'unmount byte check','ordered-removal bytes checked');
  const forged = file('wrong-loop');
  mkdirSync(forged);
  const needle = 'ok (done (value1, next, true))';
  assert.equal(text.split(needle).length,2);
  compile('compile-mutant',forged,text.replace(needle,'ok (done (value1, next, false))'));
  const refused = requireKernelFalseClaim(check('reject-mutant','AeneasStorageWitness',forged,{},true),'wrong loop exit');
  assert.match(refused,/json\.decode_escapes_loop0_loop0\.body/);
  function checkArtifacts() {
    assert.deepEqual(artifacts.map(stamp),baseline);
    assert.deepEqual([namedObject,roles,file('schedule.json')].map(stamp),[namedHash,roleHash,scheduleHash]);
  }
  checkArtifacts();
  return {checkArtifacts, baseline, namedHash, roleHash, scheduleHash, declarationSelection};
}
