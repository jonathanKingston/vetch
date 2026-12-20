import assert from 'node:assert/strict';
import {existsSync, readFileSync} from 'node:fs';
import test from 'node:test';
import {requireScannerSuccess, scannerExporter} from './compact_scanner_controls.mjs';

// Fast check for drift in the explicit project imports. Lean is still the
// authority for the complete build, including packages and generated code.
function checkImports(order) {
  const built = new Set();
  const file = name => new URL('../proof/' + name + '.lean', import.meta.url);
  for (const name of [...order, 'RunAeneasScalar']) {
    assert(!built.has(name), 'duplicate ' + name);
    const text = readFileSync(file(name), 'utf8');
    for (const [, dependency] of text.matchAll(/^[ \t]*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)/gm)) {
      if (existsSync(file(dependency))) {
        assert(built.has(dependency), name + ' needs ' + dependency + ' first');
      }
    }
    built.add(name);
  }
  assert(built.has('ExportAeneasScalar'));
}

test('isolated compact scanner exporter builds its local imports first', () => {
  checkImports(scannerExporter);
  const old = scannerExporter.filter(name => name !== 'AeneasVectorRemove');
  const diagnostic = /ExportAeneasScalar needs AeneasVectorRemove first/;
  assert.throws(() => checkImports(old), diagnostic);
  assert.throws(() => checkImports([...old, 'AeneasVectorRemove']), diagnostic);
});

test('positive scanner failures keep both Lean streams and the process classification', () => {
  const result = {status: 1, signal: null, stdout: 'unknown module prefix\n', stderr: 'diagnostic\n'};
  const lines = [];
  const check = changes => requireScannerSuccess({...result, ...changes}, 'compile', s => lines.push(s));
  assert.throws(() => check({}), /expected normal successful exit0/);
  assert.deepEqual(lines, ['compile status=1 signal=null', 'compile stdout\n' + result.stdout,
    'compile stderr\n' + result.stderr]);
  assert.throws(() => check({error: Error('ETIMEDOUT')}), /failed to start/);
  assert.throws(() => check({status: null, signal: 'SIGKILL'}), /terminated by a signal/);
  assert.throws(() => check({status: 0, stdout: 'out of memory'}), /resource failure/);
  lines.length = 0;
  check({status: 0, stdout: 'ok', stderr: ''});
  assert.deepEqual(lines, []);
});
