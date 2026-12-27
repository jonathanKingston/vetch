import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {lstatSync, readFileSync, writeFileSync} from 'node:fs';
import {join, parse, relative} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from '../lean_rejection.mjs';

export const root = fileURLToPath(new URL('../../', import.meta.url));
export const read = path => readFileSync(path, 'utf8');
export const load = path => JSON.parse(read(path));
export const hash = path => createHash('sha256').update(readFileSync(path)).digest('hex');
export const save = (path, data) => {
  writeFileSync(path, typeof data === 'string' ? data : JSON.stringify(data, null, 2)+'\n', {flag:'wx'});
  return path;
};
export const pair = js => {
  const {dir,name} = parse(js);
  return [js,join(dir,name+'.d.mts')];
};
export const moduleAt = js => import(pathToFileURL(js));
export const run = (bin, args, env={}) => spawnSync(bin, args, {cwd:root, env:{...process.env,...env}, encoding:'utf8', timeout:120000});
export function success(result, label) {
  requireProcessSuccess(result, label+'\n'+result.stdout+result.stderr);
  return result.stdout;
}
export function absent(paths) {
  for (const path of paths) assert.equal(lstatSync(path, {throwIfNoEntry:false}), undefined, path);
}
export function refusal(result, label, expected, files) {
  requireLeanRejection(result, label+'\n'+result.stderr, expected);
  assert.equal(result.stdout, '', label);
  assert.equal(result.stderr, expected+'\n', label);
  absent(files);
}
export function artifacts(js) {
  return pair(js).map(path => {
    const stat = lstatSync(path);
    assert(stat.isFile() && stat.size > 0, path);
    return {sha256:hash(path), bytes:stat.size};
  });
}
export function matchPair(js, reference) {
  assert.deepEqual(artifacts(js), artifacts(reference), js+' differs from '+reference);
}
// The frozen reference compiler prints private functions as `$rust_name`;
// the current compiler prints `$f_name`. Compare its output with a current
// module after exactly that rename, so every other byte must still agree.
export function matchReference(js, current) {
  const renamed = pair(js).map(path => {
    const text = Buffer.from(read(path).replaceAll('$rust_', '$f_'));
    return {sha256:createHash('sha256').update(text).digest('hex'), bytes:text.length};
  });
  assert.deepEqual(renamed, artifacts(current), js+' differs from '+current+' after the private-name rename');
}

export class Contracts {
  lines = [
    'type Assert<T extends true> = T;',
    'type Equal<A,B> = [A] extends [B] ? [B] extends [A] ? true : false : false;',
    'type Assignable<A,B extends A> = B;',
    'type Typed<T> = 0 extends (1 & T) ? false : true;',
  ];
  constructor(directory) { this.directory = directory; }

  async surface(js, names) {
    const api = await moduleAt(js);
    assert.deepEqual(Object.keys(api).sort(), [...names].sort(), js);
    for (const name of names) assert.equal(typeof api[name], 'function', js+' '+name);
    const type = 'M'+this.lines.length;
    this.lines.push('type '+type+' = typeof import("./'+relative(this.directory,js)+'");',
      'type Keys'+type+' = Assert<Equal<keyof '+type+', '+names.map(n=>JSON.stringify(n)).join(' | ')+'>>;');
    for (const name of names) {
      const fn = type+'['+JSON.stringify(name)+']';
      this.lines.push('type Signature'+this.lines.length+' = Assert<Typed<'+fn+'>>;',
        'type Args'+this.lines.length+' = Assert<Typed<Parameters<'+fn+'>[number]>>;',
        'type Result'+this.lines.length+' = Assert<Typed<ReturnType<'+fn+'>>>;');
    }
    return type;
  }

  compare(left, right, names) {
    for (const [before, after] of Object.entries(names)) {
      const a = left+'['+JSON.stringify(before)+']';
      const b = right+'['+JSON.stringify(after)+']';
      this.lines.push('type Forward'+this.lines.length+' = Assignable<'+a+', '+b+'>;',
        'type Reverse'+this.lines.length+' = Assignable<'+b+', '+a+'>;');
    }
  }

  check() {
    const file = save(join(this.directory,'contracts.mts'),this.lines.join('\n')+'\n');
    success(run(process.execPath, [join(root,'node_modules/typescript/bin/tsc'),
      '--strict','--noEmit','--target','es2024','--module','NodeNext',file]), 'strict declaration contracts');
  }
}
