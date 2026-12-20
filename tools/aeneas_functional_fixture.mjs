// Shared pinned extraction and invocation. Each suite uses its own fresh
// directory, ordered command log and completion receipt.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { appendFileSync, existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';
import { falseClaim } from './aeneas_certificate.mjs';

export function functionalFixture({root, stage, bundle, lean, out, integrated}) {
  const lake = join(bundle, 'backends/lean/.lake');
  const packages = readdirSync(join(lake, 'packages')).sort()
    .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
  const env = {
    ...process.env,
    LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
  };
  const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  const exporter = ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
  const receipt = { complete: false, commands: [] };
  const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
  const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(receipt, null, 2) + '\n');

  function printOutput(result) {
    process.stdout.write(result.stdout ?? '');
    process.stderr.write(result.stderr ?? '');
  }
  function capture(label, command, argv, input, cwd = out, timeout = 120_000, extra = {}) {
    const result = spawnSync(command, argv, {
      cwd, env: {...env, ...extra}, input, encoding: 'utf8', timeout, maxBuffer: 16 * 1024 * 1024,
    });
    for (const stream of ['stdout', 'stderr'])
      writeFileSync(join(out, label + '.' + stream), result[stream] ?? '');
    receipt.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
    save();
    return result;
  }
  function invoke(label, command, ...args) {
    const result = capture(label, command, ...args);
    if (integrated && command === lean) printOutput(result);
    return result;
  }
  function checkFalseClaim(tag, label, path, obligation) {
    const log = integrated && process.env.VETCH_EXPECTED_REJECTIONS_LOG;
    const result = (log ? capture : invoke)(tag, lean, [...kernel, path]);
    try {
      falseClaim(result, label, path, obligation);
      if (log) {
        appendFileSync(log, `\n=== ${path} (${obligation}) ===\n` +
          `--- stdout ---\n${result.stdout}\n--- stderr ---\n${result.stderr}\n`);
      }
    } catch (error) {
      if (log) printOutput(result);
      throw error;
    }
    if (log) console.log(`[validation] expected Lean rejection passed: ${label} (${obligation})`);
  }
  function run(...args) {
    const result = invoke(...args);
    requireProcessSuccess(result, args[0]);
    return result.stdout;
  }
  function extract(module, namespace, source, split = false, crateName = module.toLowerCase(), selected = []) {
    const llbc = join(out, module + '.llbc');
    const dest = split ? join(out, module) : out;
    if (split) mkdirSync(dest);
    run(module + '-charon', join(bundle, 'charon'), [
      'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
      ...selected.flatMap(name => ['--start-from', crateName + '::' + name]),
      '--dest-file=' + llbc, '--', '--crate-name=' + crateName, '--crate-type=lib',
      '--edition=2024', '-C', 'overflow-checks=on', source,
    ]);
    run(module + '-aeneas', join(bundle, 'aeneas'), [
      '-backend', 'lean', llbc, '-dest', dest, '-namespace', namespace, ...(split ? ['-split-files'] : []),
    ]);
    const result = { rust: sha(source), llbc: sha(llbc) };
    if (split) {
      const template = join(dest, 'FunsExternal_Template.lean');
      writeFileSync(join(dest, 'FunsExternal.lean'), bindBorrowedText(readFileSync(template, 'utf8')));
      result.template = sha(template);
    }
    for (const section of split ? ['Types', 'FunsExternal', 'Funs'] : [module]) {
      const file = join(dest, section + '.lean');
      run(module + '-' + section + '-kernel', lean, [...kernel, '-o', join(dest, section + '.olean'), file]);
      result[section] = sha(file);
    }
    return result;
  }
  function exportArgs(module, names, stem, modes) {
    return [...exporter, module, names.join(','), join(out, stem + '.json'), join(out, stem + '.lean'),
      stem + '.json', '--closed-calls', ...modes];
  }
  function refused(result, diagnostic, marker, stem, suffixes) {
    assert.equal(result.stderr, marker + diagnostic + '\n');
    requireLeanRejection({ ...result, stderr: result.stderr.slice(marker.length) }, stem, diagnostic);
    assert.equal(result.stdout, '');
    // Some callers pass the absolute destination used in exportArgs.
    // Joining it to out a second time can hide a partial publication.
    assert.equal(typeof stem, 'string');
    assert(stem.length > 0);
    const base = resolve(out, stem);
    assert.equal(dirname(base), resolve(out), 'expected an output in the fixture directory');
    assert.deepEqual(suffixes, marker === 'uncaught exception: ' ? ['.json', '.lean'] : ['.mjs', '.d.mts']);
    for (const suffix of suffixes) {
      const path = base + suffix;
      assert(!lstatSync(path, { throwIfNoEntry: false }), path);
    }
  }
  return {kernel, receipt, sha, save, invoke, run, extract, exportArgs, refused, checkFalseClaim, leanPath: env.LEAN_PATH};
}
