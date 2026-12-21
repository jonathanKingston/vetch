// Only the original browser inputs and the two public Aeneas artifacts
// enter the site. Neither the legacy nor the LLBC output is staged there.
import assert from 'node:assert/strict';
import {copyFileSync, cpSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {checkStaticText} from '../../aeneas_static_text_checks.mjs';
import {checkEffects, prepareEffects} from '../../aeneas_static_text_effects.mjs';
import {hash, moduleAt, pair, root, save} from '../../cli_parity/checks.mjs';
import {checkPackage} from '../../cli_parity/package.mjs';

export async function checkCounter(out, files) {
  const dir = join(out, 'counter'), comparison = join(dir, 'comparison');
  mkdirSync(dir);
  mkdirSync(comparison);
  mkdirSync(join(dir, 'dist'));
  mkdirSync(join(dir, 'browser'));
  for (const name of ['test.html', 'index.html', 'main.mjs', 'host.mjs']) {
    copyFileSync(join(root, 'browser', name), join(dir, 'browser', name));
  }
  cpSync(join(root, 'node_modules/d3-format'), join(dir, 'node_modules/d3-format'), {recursive: true});
  const modules = {};
  for (const name of ['counter', 'host']) {
    const original = pair(files[name].candidate);
    for (const dest of [join(dir, 'dist', name + '.mjs'), join(comparison, name + '.whole.mjs')]) {
      for (const [i, path] of pair(dest).entries()) {
        copyFileSync(original[i], path);
        assert.equal(hash(path), hash(original[i]));
      }
    }
    const [js, declarations] = original.map(hash);
    modules[name] = {whole: {js, declarations}};
  }
  const effects = join(dir, 'effects');
  prepareEffects(effects);
  const checks = {};
  for (const [name, js] of Object.entries(files.host)) {
    const element = {};
    globalThis.document = {getElementById(id) {assert.equal(id, 'count'); return element;}};
    try {
      checks[name] = checkStaticText(await moduleAt(js), element);
      assert.deepEqual(checks[name], {valid: 11, panics: 5, invalid: 23});
    } finally {
      delete globalThis.document;
    }
    const copy = join(effects, 'dist', name + '.mjs');
    copyFileSync(js, copy);
    assert.equal(hash(js), hash(copy));
    await checkEffects(effects, copy, name === 'candidate');
  }
  const site = await checkPackage(dir);
  save(join(dir, 'report.json'), {modules, site, checks});
  return {modules, checks, bundle: site.bundle};
}
