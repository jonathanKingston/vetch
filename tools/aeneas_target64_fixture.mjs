import assert from 'node:assert/strict';
import {hash, load, read, save} from './cli_parity/checks.mjs';

// The Charon target is independent of the platform running the Lean kernel.
// Bind both exact files before admitting pointer-sized operations.
export function target64(f, file, moduleName) {
  return target(f, file, moduleName, 8);
}

export function boundedBytes32(f, file, moduleName) {
  return target(f, file, moduleName, 4);
}

export function decisions32(f, file, moduleName) {
  return target(f, file, moduleName, 4, '--fixed-decisions32');
}

function target(f, file, moduleName, pointerBytes, mode32 = '--bounded-byte-slices32') {
  const llbc = file(moduleName + '.llbc'), source = file(moduleName + '.lean');
  const targets = load(llbc).translated.target_information;
  assert.equal(targets.length, 1);
  assert.equal(targets[0].value.target_pointer_size, pointerBytes);
  const width = save(file('Width.lean'), 'def main : IO Unit := IO.println System.Platform.numBits\n');
  const bits = Number(f.run('width', 'lean', [...f.kernel, '--run', width]).trim());
  assert.equal(bits, 64);
  const artifacts = {module_name: moduleName, llbc: read(llbc), lean_module: read(source)};
  const header = {version: 1, module_name: artifacts.module_name, target_key: targets[0].key,
    pointer_bytes: pointerBytes, lean_pointer_bits: bits, llbc_sha256: hash(llbc), llbc_bytes: Buffer.byteLength(artifacts.llbc),
    lean_sha256: hash(source), lean_bytes: Buffer.byteLength(artifacts.lean_module)};
  const flags = [pointerBytes === 8 ? '--source-target64' : mode32, save(file('header.json'), header), llbc, source];
  return {artifacts, header, llbc, flags};
}
