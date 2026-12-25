import assert from 'node:assert/strict';
import {join} from 'node:path';
import {read, root} from '../../cli_parity/checks.mjs';
import {requireLeanRejection, requireProcessSuccess} from '../../lean_rejection.mjs';

// Replay an integrated fixture with all of its original proof and mutation
// checks. Some fixtures forward expected exporter failures on stderr. Keep
// the raw stream, match every byte in order against the child log, and only
// consume the leading marker on a checked exporter refusal. The fixture
// itself checks the specific diagnostic and absence of published files.
export function checkedSuite(ctx, bundle, script, negatives, {options = [], runtime = true, control = false} = {}) {
  const {f, file, stage, bin, retain} = ctx;
  const dir = file(script);
  const args = [join(root, 'tools/aeneas_' + script + '.mjs'), stage, bundle, bin, dir];
  if (runtime) args.push(join(stage, 'scalar.mjs'));
  const result = f.invoke(script, process.execPath, [...args, ...options], undefined, root, 900000);
  if (result.status !== 0 || result.signal || result.error) requireProcessSuccess(result, script);
  const report = retain(dir);
  let raw = '', checked = '';
  const observed = [];
  function verify(path, receipt, expected) {
    assert.equal(new Set(receipt.commands.map(c => c.label)).size, receipt.commands.length);
    for (const cmd of receipt.commands.filter(c => c.command === 'lean')) {
      const stderr = read(join(path, cmd.label + '.stderr'));
      raw += stderr;
      if (!expected.includes(cmd.label)) {
        checked += stderr;
        continue;
      }
      assert.deepEqual(cmd.argv.slice(0, 3), ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')]);
      const marker = 'uncaught exception: ';
      assert(stderr.startsWith(marker));
      const reason = stderr.slice(marker.length);
      assert(reason.trim());
      const stdout = read(join(path, cmd.label + '.stdout'));
      assert.equal(stdout, '');
      requireLeanRejection({...cmd, stdout, stderr: reason}, cmd.label, reason);
      observed.push(cmd.label);
      checked += reason;
    }
  }
  verify(dir, report, negatives);
  if (control) {
    const extra = join(dir, 'control');
    verify(extra, retain(extra), []);
  }
  assert.deepEqual(observed, negatives);
  assert.equal(result.stderr, raw);
  requireProcessSuccess({...result, stderr: checked}, script);
  return {path: name => join(dir, name), report};
}
