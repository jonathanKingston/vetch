// Exercise the actual checked DOM tables and entry modules from build.sh.
// Browser behavior and callback proofs stay in the existing application gates.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {buildSync} from 'esbuild';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {dirname, join, relative} from 'node:path';
import {hash, load, matchPair, read, root, run, save, success} from './checks.mjs';

export function bundle(dir, assets) {
  const options = {absWorkingDir:dir,entryPoints:['todo-entry.mjs'],bundle:true,format:'esm',target:'es2024',
    banner:{js:'// Generated from Rust LLBC and Lean browser bindings.'},metafile:true,write:false};
  const build = buildSync(options);
  assert.deepEqual(Object.keys(build.metafile.inputs).sort(),[...assets,'todo-dom.mjs'].sort());
  assert.equal(build.outputFiles.length,1);
  assert.deepEqual(build.outputFiles[0].contents,buildSync(options).outputFiles[0].contents);
  save(join(dir,'todo-app.mjs'),build.outputFiles[0].text);
  const expected = [...assets,'todo-dom.mjs','todo-dom.d.mts','todo-app.mjs'].sort();
  assert.deepEqual(readdirSync(dir).sort(),expected);
  return Object.fromEntries(expected.map(name=>[name,hash(join(dir,name))]));
}

// Stage the page's real relative URLs without the source tree, test scripts
// or legacy scalar helpers. Browser execution stays in the application gates.
export function site(source,dir,bundleFile) {
  const page = 'browser/todo/index.html';
  const assets = {
    [page]:join(source,page),
    'browser/todo/app.css':join(source,'browser/todo/app.css'),
    'dist/todo-app.mjs':bundleFile,
  };
  const lock = load(join(root,'package-lock.json')).packages;
  for (const [name,sheet] of [['todomvc-common','base.css'],['todomvc-app-css','index.css']]) {
    const pkg = 'node_modules/'+name;
    assert.equal(load(join(root,pkg,'package.json')).version,lock[pkg].version);
    assets[pkg+'/'+sheet] = join(root,pkg,sheet);
  }
  const files = {};
  for (const [key,original] of Object.entries(assets)) {
    const file = join(dir,key);
    mkdirSync(dirname(file),{recursive:true});
    copyFileSync(original,file);
    files[key] = hash(file);
    assert.equal(files[key],hash(original));
  }
  const links = [...read(join(dir,page)).matchAll(/(?:href|src)="([^"]+)"/g)].map(m=>join(dirname(page),m[1]));
  assert.deepEqual(links.sort(),Object.keys(assets).filter(k=>k!==page).sort());
  const paths = readdirSync(dir,{recursive:true,withFileTypes:true}).filter(e=>!e.isDirectory()).map(e=>{
    assert(e.isFile());
    return relative(dir,join(e.parentPath,e.name));
  });
  assert.deepEqual(paths.sort(),Object.keys(assets).sort());
  return files;
}

export async function checkDom({inputs,bin,path,config,old,direct,bridge,compare,authorityGap,storage}) {
  const generator = join(bin,'webidl-dom-bindgen');
  const idl = path('idl');
  success(run(generator,[join(root,'node_modules/@webref/idl'),idl]),'production Web IDL generator');
  assert.equal(hash(join(idl,'webidl.rs')),hash(join(root,'browser-rust/js-dom/src/webidl.rs')));
  assert.equal(hash(join(idl,'core-dom-hosts.json')),hash(join(root,'emitter/CORE-DOM-HOSTS.json')));
  const revision = read(join(inputs,'original/source-revision')).trim();
  assert.equal(revision,read(join(root,'tools/fixtures/original-todo-revision')).trim());
  const result = {revision,generator:hash(generator)};
  for (const name of ['revised','original']) {
    const revised = name==='revised';
    const names = revised ? ['mount','unmount'] : ['mount','on_event','unmount'];
    const source = join(inputs,name,'todo-dom.llbc');
    const policy = join(inputs,name,'dom-bindings.json');
    const table = load(policy);
    assert.deepEqual(table.export_only,names);
    assert.equal(table.callback_state,revised?'mount':undefined);
    assert.deepEqual(Object.keys(table.imports).sort(),Object.keys(table.host_signatures).sort());
    for (const [symbol,link] of Object.entries(table.imports)) assert.deepEqual(link,['./dom-checked.mjs',symbol]);
    const receipt = {source:hash(source),bindings:hash(policy)};
    const flags = ['--host-bindings',policy,'--wire-views'];
    direct(name+'-no-external',source,names,{flags,reason:storage});
    flags.push('--external-views');
    bridge(name,source,policy,authorityGap);
    bridge(name+'-no-policy',source,policy,authorityGap,['--canonical-output']);
    bridge(name+'-ordinary-policy',source,policy,authorityGap,['--canonical-output',...flags.slice(0,2)]);
    const external = ['--canonical-output',...flags];
    const disagreement = 'production bindings disagree with external authority';
    const mutations = [
      ['module',b=>Object.values(b.imports)[0][0]='./dom-unchecked.mjs'],
      ['alias',b=>Object.values(b.imports)[0][1]='renamed'],
      ['signature',b=>Object.values(b.host_signatures)[0][0]=['bool','bool','bool']],
      ['partial',b=>b.export_only.pop()],
      ['extra',b=>b.export_only.push('unknown')],
      ['rename',b=>b.exports={mount:'start'}],
      ['state',b=>b.callback_state='unmount'],
      ['missing',b=>delete b.host_signatures],
    ];
    if (revised) mutations.push(['missing-state',b=>delete b.callback_state]);
    for (const [label,change] of mutations) {
      const b = structuredClone(table);
      change(b);
      const id = name+'-'+label;
      const modified = config(id,b);
      bridge(id,source,modified,disagreement,external);
      if (label==='signature') {
        // Even an identical unreviewed request and policy must be refused.
        bridge(id+'-self',source,modified,'unapproved external host table',
          ['--canonical-output','--host-bindings',modified,'--wire-views','--external-views']);
      }
    }
    bridge(name+'-other-policy',source,policy,disagreement,
      ['--canonical-output','--host-bindings',join(inputs,revised?'original':'revised','dom-bindings.json'),
        '--wire-views','--external-views']);
    if (!revised) {
      const doc = load(source);
      llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.is_extern).signature.is_unsafe = true;
      const mutated = save(path('dom-unsafe.llbc'),doc);
      const reason = 'host requires safe nonvariadic Rust signature';
      direct('dom-unsafe',mutated,names,{flags,reason});
      bridge('dom-unsafe',mutated,policy,reason,external);
    }
    const repeat = direct(name+'-repeat',source,names,{flags});
    const files = [];
    for (const backend of ['legacy','direct','bridge']) {
      const dir = path(name+'/'+backend+'/dist');
      mkdirSync(dir,{recursive:true});
      const assets = ['dom-checked.mjs','todo-entry.mjs'];
      for (const file of assets) copyFileSync(join(inputs,name,'dist',file),join(dir,file));
      if (revised) {
        assets.push('dom-idl.mjs');
        copyFileSync(join(idl,'dom-idl.mjs'),join(dir,'dom-idl.mjs'));
      }
      const output = join(dir,'todo-dom.mjs');
      if (backend==='legacy') {
        assets.push('scalar.mjs');
        copyFileSync(join(inputs,'scalar.mjs'),join(dir,'scalar.mjs'));
        old(name,source,policy,null,output);
      } else {
        if (backend==='direct') direct(name,source,names,{flags,output});
        else bridge(name+'-canonical',source,policy,null,external,output);
        matchPair(output,repeat);
      }
      receipt[backend] = bundle(dir,assets);
      files.push(output);
    }
    assert.deepEqual(receipt.bridge,receipt.direct);
    receipt.site = site(revised?root:join(inputs,name,'source'),path(name+'/site'),path(name+'/bridge/dist/todo-app.mjs'));
    assert.equal(receipt.site['dist/todo-app.mjs'],receipt.bridge['todo-app.mjs']);
    for (const file of files.slice(1)) await compare(files[0],file,names);
    assert.equal(hash(source),receipt.source);
    assert.equal(hash(policy),receipt.bindings);
    result[name] = receipt;
  }
  return result;
}
