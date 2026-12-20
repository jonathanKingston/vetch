// Writes the manifest for emitting the Aeneas scanner unit, the same one tools/aeneas_scanner.mjs writes.
// usage: node compact_scanner_manifest.mjs NAMESPACE SCANNER_LLBC SCANNER_LEAN OUT
import fs from 'node:fs';

const [namespace, llbc, lean, out] = process.argv.slice(2);
if (!out) throw new Error('usage: compact_scanner_manifest.mjs NAMESPACE SCANNER_LLBC SCANNER_LEAN OUT');
fs.writeFileSync(out, JSON.stringify({
  roots: [namespace + '.scan'],
  exports: [{ name: 'scan', function: 0 }],
  boundary: 'checked_rust_scalars',
  source_artifacts: {
    module_name: 'Scanner',
    llbc: fs.readFileSync(llbc).toString('utf8'),
    lean_module: fs.readFileSync(lean).toString('utf8'),
  },
}));
