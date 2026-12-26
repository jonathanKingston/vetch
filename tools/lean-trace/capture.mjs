#!/usr/bin/env node
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, realpathSync, rmSync, statSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const MAX_BYTES = 256 * 1024;
const lean = process.env.LEAN ?? 'lean';
const helper = fileURLToPath(new URL('./AutoTrace.lean', import.meta.url));
const run = (args, timeout) => {
  const result = spawnSync(lean, args, {timeout, killSignal:'SIGKILL', encoding:'utf8', maxBuffer:1024*1024});
  if (result.error?.code === 'ETIMEDOUT') throw Error('Lean capture timed out.');
  if (result.error) throw result.error;
  if (result.status !== 0) throw Error((result.stderr + result.stdout).trim() || 'Lean did not complete the capture.');
  return result.stdout.trim();
};

let directory;
try {
  if (process.argv.length !== 3 || !process.argv[2].endsWith('.lean')) {
    throw Error('Usage: lake env node capture.mjs TrustedProof.lean');
  }
  const source = realpathSync(process.argv[2]);
  const file = statSync(source);
  if (!file.isFile() || file.size > MAX_BYTES) throw Error('Use a regular Lean source file under 256 KiB.');
  if (!/^Lean \(version 4\.36\.0,/.test(run(['--version'], 5000))) {
    throw Error('This capture tool requires Lean 4.36.0.');
  }
  const sysroot = run(['--print-prefix'], 5000);
  directory = mkdtempSync(join(tmpdir(), 'vetch-lean-trace-'));
  const output = join(directory, 'trace.jsonl');
  run(['--run', helper, source, output, sysroot], 30000);
  if (statSync(output).size > MAX_BYTES) throw Error('Capture exceeds 256 KiB.');
  process.stdout.write(readFileSync(output));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
} finally {
  if (directory) rmSync(directory, {recursive:true,force:true});
}
