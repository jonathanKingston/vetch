// Serve only the two checked sets of modules, the native oracle and the
// test page. Snapshot each response once, checking the transcript bytes.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {once} from 'node:events';
import {mkdirSync, readFileSync} from 'node:fs';
import {createServer} from 'node:http';
import {join, resolve} from 'node:path';
import {waitForCompletion} from '../../browser_completion.mjs';
import {artifacts, load, matchPair, root, save} from '../../cli_parity/checks.mjs';

const supplement = process.argv[2] === '--switches';
if (supplement) process.argv.splice(2, 1);
const noSandbox = supplement && process.argv[5] === '--chrome-no-sandbox';
if (noSandbox) process.argv.splice(5, 1);
assert.equal(process.argv.length, 5, 'expected [--switches] CHROME BYTE_COMMANDS NEW_DIRECTORY');
const [chrome, inputs, outputDir] = process.argv.slice(2).map(p => resolve(p));
const report = load(join(inputs, 'report.json'));
assert.equal(report.complete, true);
const ids = Object.keys(report.cases);
if (supplement) assert.deepEqual(ids, ['keywords', 'switch-host', 'switch-wasm32']);
else assert.equal(ids.length, 26);
const bodies = new Map(), hashes = {};
function snapshot(path, file, expected) {
  const bytes = readFileSync(file);
  const sha = createHash('sha256').update(bytes).digest('hex');
  if (expected) assert.equal(sha, expected, path);
  hashes[path] = sha;
  bodies.set('/' + path, bytes);
  return bytes;
}
for (const id of ids) {
  assert.match(id, /^[a-z0-9_-]+$/);
  for (const [profile, label] of [['reference', 'reference'], ['candidate', 'output']]) {
    const path = profile + '/' + id + '.mjs', file = join(inputs, path);
    assert.deepEqual(artifacts(file), report.cases[id][label]);
    snapshot(path, file, report.cases[id][label][0].sha256);
    if (profile === 'candidate') matchPair(file, join(inputs, 'repeat', id + '.mjs'));
  }
}
if (supplement) {
  snapshot('reference/scalar.mjs', join(inputs, 'reference/scalar.mjs'), report.scalar);
  snapshot('llbc_u8_switch_assertions.mjs', join(root, 'tools/llbc_u8_switch_assertions.mjs'));
  snapshot('index.html', join(import.meta.dirname, 'public_switch_page.html'));
} else {
  for (const name of ['scalar', 'scalar-add']) {
    const path = 'reference/' + name + '.mjs';
    snapshot(path, join(inputs, path), report.runtime[name]);
  }
  for (const name of ['scanner_unit_cases.mjs', 'byte_index_cases.mjs'])
    snapshot(name, join(root, 'tools', name));
  snapshot('index.html', join(import.meta.dirname, 'public_byte_page.html'));
  const native = snapshot('native.json', join(inputs, 'expected.json'), report.observations.native);
  const {expected} = JSON.parse(native);
  assert.equal(expected.length, 4247);
  bodies.set('/inputs.json', Buffer.from(JSON.stringify({ids, expected})));
}
mkdirSync(outputDir);
const requested = new Set();
const server = createServer((req, res) => {
  const path = new URL(req.url, 'http://localhost/').pathname;
  if (!bodies.has(path)) return res.writeHead(404).end();
  requested.add(path);
  res.setHeader('Content-Type', path.endsWith('.mjs') ? 'text/javascript' :
    path.endsWith('.html') ? 'text/html' : 'application/json');
  res.end(bodies.get(path));
});
server.listen(0, '127.0.0.1');
await once(server, 'listening');
try {
  const url = 'http://127.0.0.1:' + server.address().port + '/index.html';
  const pending = supplement ? 'Checking byte switches' : 'Checking byte views';
  const expected = supplement ? 'PUBLIC BYTE SWITCHES PASS' : 'PUBLIC BYTE COMMANDS PASS';
  await waitForCompletion({chrome, url, pending, expected, outputDir, noSandbox});
  for (const id of ids) for (const profile of ['reference', 'candidate'])
    assert(requested.has('/' + profile + '/' + id + '.mjs'));
  save(join(outputDir, 'receipt.json'), {hashes, command: report.command, ids});
  if (supplement) console.log('Chromium checked both byte-switch targets and renamed exports.');
  else console.log('Chromium checked', ids.length, 'byte commands including nine scanner profiles.');
} finally {
  server.close();
}
