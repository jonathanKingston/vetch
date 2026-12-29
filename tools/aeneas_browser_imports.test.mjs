import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {buildSync} from 'esbuild';
import ts from 'typescript-legacy-parser';

// Resolve the pages' static imports before the long proof build. The
// generated fixtures and dynamic imports are exercised later in Chromium.
const root = fileURLToPath(new URL('../', import.meta.url));
const resolveDir = fileURLToPath(new URL('../browser/', import.meta.url));
for (const page of ['aeneas-word-bits-test.html', 'aeneas-records-test.html']) {
  test(page + ' loads the shared remainder checks without Node dependencies', () => {
    const html = readFileSync(new URL('../browser/' + page, import.meta.url), 'utf8');
    const modules = [...html.matchAll(/<script type="module">([\s\S]*?)<\/script>/g)];
    assert.equal(modules.length, 1);
    const source = ts.createSourceFile(page + '.mjs', modules[0][1], ts.ScriptTarget.ES2024);
    assert.deepEqual(source.parseDiagnostics, []);
    const contents = source.statements.filter(ts.isImportDeclaration)
      .map(statement => statement.getText(source)).join('\n');
    const {metafile} = buildSync({
      absWorkingDir: root, stdin: {contents, resolveDir, sourcefile: page},
      platform: 'browser', format: 'esm', bundle: true, write: false, metafile: true,
      external: ['../target/browser-fixtures/*'], logLevel: 'silent',
    });
    assert.ok(metafile.inputs['tools/aeneas_guarded_rem_checks.mjs']);
  });
}

test('browser import maps and the bundled host select the same d3-format entry', () => {
  const {metafile} = buildSync({
    absWorkingDir: root, entryPoints: ['browser/host.mjs'], platform: 'browser',
    format: 'esm', bundle: true, write: false, metafile: true,
  });
  const entry = 'node_modules/d3-format/dist/d3-format.mjs';
  assert.deepEqual(Object.keys(metafile.inputs).sort(), ['browser/host.mjs', entry]);
  for (const page of ['index.html', 'test.html', 'aeneas-records-test.html']) {
    const html = readFileSync(new URL('../browser/' + page, import.meta.url), 'utf8');
    const maps = [...html.matchAll(/<script type="importmap">([\s\S]*?)<\/script>/g)];
    assert.equal(maps.length, 1, page);
    assert.equal(JSON.parse(maps[0][1]).imports['d3-format'], '../' + entry, page);
  }
});
