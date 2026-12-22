// Independent loop forgeries share only immutable inputs. The byte-positive
// check and its corresponding rejection always use the same private unit.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {isMainThread} from 'node:worker_threads';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {runIndependentGroups} from './aeneas_parallel.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
import {forgeLoopCertificate, withoutLoopSourceProofs, repairLeafWitnesses} from './loop_certificate.mjs';
import {forgeProductDecoder, withoutSelectedDecoderClaims} from './product_certificate.mjs';

const edits = {
  swap: ['(.cont [(.local 3),(.local 2),(.local 1)])', '(.cont [(.local 3),(.local 1),(.local 2)])',
    '["continue",[["local",3],["local",2],["local",1]]]', '["continue",[["local",3],["local",1],["local",2]]]'],
  add: ['(.add (.param 1) (.literal ⟨1, by decide⟩))', '(.ret (.param 1))',
    '["add",["param",1],["literal",1]]', '["ret",["param",1]]'],
};

export function checkLoopControl(key, json, certificate, check) {
  if (key === 'stale') {
    json += ' ';
  } else if (key === 'decoder') {
    // Drop only the selected decoder's two laws and dependent source claim.
    const mutation = forgeProductDecoder(certificate, json, 'LoopProof.record_loop');
    const positive = withoutSelectedDecoderClaims(mutation);
    requireClosedCompletion(check(json, positive), positive, 'Selected wrong-decoder byte control',
      JSON.parse(json).functions.length, {kind: 'source-excluded', index: mutation.program});
    certificate = mutation.certificate;
  } else {
    const edit = edits[key];
    const mutation = forgeLoopCertificate(certificate, json, ...edit);
    json = mutation.json;
    // The node kind changed. Repair only the selected leaf's local encoder law.
    certificate = key === 'add'
      ? repairLeafWitnesses(mutation.certificate, mutation.program, edit[1], 'encode_add_bytes', 1)
      : mutation.certificate;
    const positive = withoutLoopSourceProofs(certificate);
    requireClosedCompletion(check(json, positive), positive, 'Byte-coherent loop control',
      JSON.parse(json).functions.length, 'callee-only');
  }
  requireKernelFalseClaim(check(json, certificate), 'Forged automatic loop source/byte certificate');
}

export async function runLoopControls(root, out, leanPath, ...proofArgs) {
  const env = {...process.env, LEAN_PATH: leanPath};
  await runIndependentGroups({
    entry: import.meta.url, argv: [root, out, leanPath, ...proofArgs],
    keys: ['stale', 'swap', 'add', 'decoder'],
    run(key) {
      const dir = mkdtempSync(join(out, key + '-'));
      const certificate = join(dir, 'Artifact.lean');
      try {
        checkLoopControl(key, readFileSync(join(out, 'unit.json'), 'utf8'),
          readFileSync(join(out, 'Artifact.lean'), 'utf8'), (json, proof) => {
            writeFileSync(join(dir, 'unit.json'), json);
            writeFileSync(certificate, proof);
            return spawnSync('lean', [...proofArgs, certificate], {cwd: root, env, encoding: 'utf8'});
          });
        return key;
      } finally {
        rmSync(dir, {recursive: true, force: true});
      }
    },
    onFinish(key, checked) { assert.equal(checked, key); },
  });
}

if (!isMainThread) await runLoopControls(...process.argv.slice(2));
