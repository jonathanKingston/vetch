// Compare exact unminified Vetch snapshots from the compiler PRs.
// CPU profiles, clone counters and wall-clock timings are separate runs.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { Session } from 'node:inspector/promises';
import { cpus } from 'node:os';
import { chromium } from 'playwright';
import { workloads } from './fixtures.mjs';

const words = process.argv.includes('--words');
const revisions = words ? {
  iterators: '48a35703775841da8ddad6dd64e1dad486c85515',
  reads: 'ae8a25279513b3c551356c50b92f0152f840764a',
  zipped: 'db0890dc17c5f66b5e6085cc8970c1d4d530c2b1',
  enumerated: '217f951196fe1c0ca468855dfd730162a3cde203',
  writes: '5c965cd6c05e9b59e1aa13f8f871408176d42869',
} : {
  baseline: 'c004a1bd288465977fdd26c9635842b04cf2afec',
  sharing: 'e378d77e0a8ce14eba87d49477fa04ce44b00db1',
  indexing: '21d36c5b87bc4b07db8e62a8c1dc34213ee72cd8',
  iterators: '48a35703775841da8ddad6dd64e1dad486c85515',
};
const read = file => readFileSync(file, 'utf8');
const uri = code => 'data:text/javascript;base64,' + Buffer.from(code).toString('base64');
const names = [...Object.keys(revisions), 'sjcl'];
const rows = workloads.filter(r => r.key === undefined);
const asBytes = msg => Uint8Array.from(Buffer.from(msg, 'hex'));
for (const row of rows) row.expected = createHash('sha256').update(asBytes(row.message)).digest('hex');
const hot = process.argv.slice(2).find(arg => arg !== '--words');
if (hot) {
  assert(names.includes(hot));
  const { sha256, default: adapter } = await import(hot === 'sjcl' ?
    './adapters/sjcl.mjs' : './out/' + hot + '.mjs');
  const fn = sha256 ?? adapter;
  const msg = asBytes(rows[1].message);
  let sink = 0;
  function run(ms) {
    const start = performance.now();
    while (performance.now() - start < ms) {
      for (let i = 0; i < 32; ++i) sink ^= fn(msg)[i];
    }
  }
  const session = new Session();
  session.connect();
  try {
    await session.post('Profiler.enable');
    await session.post('Profiler.setSamplingInterval', { interval: 250 });
    run(700);
    await session.post('Profiler.start');
    run(3500);
    const { profile } = await session.post('Profiler.stop');
    writeFileSync('out/' + hot + '.cpuprofile', JSON.stringify(profile));
  } finally {
    session.disconnect();
  }
  console.log(hot, sink);
} else {
  await main();
}

function profile(name, code) {
  const path = name + '.cpuprofile';
  execFileSync(process.execPath, ['profile.mjs', name, ...(words ? ['--words'] : [])]);
  const { nodes, samples } = JSON.parse(read('out/' + path));
  const hits = new Map();
  const lines = code.split('\n');
  let table = 0, other = 0;
  for (const { callFrame, hitCount, positionTicks } of nodes) {
    const label = callFrame.functionName || '<anonymous>';
    hits.set(label, (hits.get(label) ?? 0) + hitCount);
    if (name === 'sjcl' || !callFrame.url.endsWith('/out/' + name + '.mjs')) continue;
    for (const { line, ticks } of positionTicks ?? []) {
      if (lines[line-1].includes('.map(row')) table += ticks;
      else if (lines[line-1].includes('.slice()')) other += ticks;
    }
  }
  const top = Object.fromEntries([...hits].sort((a,b) => b[1]-a[1]).slice(0,16));
  return { samples: samples.length, top, table, other };
}

async function copies(code) {
  // Count specific calls separately from timing. The source strings are
  // fixed by the pinned compiler revisions. No instrumented module is timed.
  const observed = 'export let slices=0,rows=0,slots=0,views=0,conversions=0;\n' + code
    .replaceAll('constructor(array, i) {', 'constructor(array, i) { slots++;')
    .replaceAll('this.bytes.subarray(start, end)', '(views++,this.bytes.subarray(start, end))')
    .replaceAll('function $tryArray(a, n) {', 'function $tryArray(a, n) { conversions++;')
    .replaceAll('.slice()', '.slice((slices++,0))')
    .replaceAll('.map(row => row.slice', '.map(row => (rows++,row).slice');
  const m = await import(uri(observed));
  m.sha256(new Uint8Array(0));
  const keys = words ? ['slices', 'slots', 'views', 'conversions'] : ['slices', 'rows'];
  const before = keys.map(k => m[k]);
  const digest = m.sha256(asBytes(rows[1].message));
  assert.equal(Buffer.from(digest).toString('hex'), rows[1].expected);
  return Object.fromEntries(keys.map((k, i) => [k, m[k] - before[i]]));
}

async function measure({ modules, rows }) {
  const fns = {};
  for (const [name,url] of Object.entries(modules)) {
    const m = await import(url);
    fns[name] = m.sha256 ?? m.default;
  }
  const order = Object.keys(fns);
  const results = [];
  let sink = 0;
  for (const { message, expected } of rows) {
    const msg = Uint8Array.from(message.match(/../g), x => parseInt(x,16));
    const n = ({32: 2000, 1024: 400, 65536: 8})[msg.length];
    const samples = {};
    for (const name of order) {
      const got = Array.from(fns[name](msg), x => x.toString(16).padStart(2,'0')).join('');
      if (got !== expected) throw Error('Incorrect digest for ' + name);
      samples[name] = [];
    }
    for (let trial = 0; trial < 8; ++trial) {
      for (const name of order) {
        const fn = fns[name];
        const start = performance.now();
        for (let i = 0; i < n; ++i) sink ^= fn(msg)[i%32];
        if (trial) samples[name].push((performance.now() - start) * 1000 / n);
      }
      order.push(order.shift());
    }
    results.push({ bytes: msg.length, n, samples });
  }
  globalThis.profileSink = sink;
  return results;
}

async function main() {
  const modules = {}, counters = {}, profiles = {};
  for (const name of names) {
    if (name === 'sjcl') {
      modules[name] = uri(read('adapters/sjcl.mjs').replace('../out/sjcl.mjs', uri(read('out/sjcl.mjs'))));
      profiles[name] = profile(name, '');
      continue;
    }
    const code = execFileSync('git', ['show', revisions[name] + ':examples/crypto/golden/llbc.mjs'],
      { encoding: 'utf8' });
    writeFileSync('out/' + name + '.mjs', code);
    modules[name] = uri(code);
    counters[name] = await copies(code);
    profiles[name] = profile(name, code);
    console.log(name, counters[name]);
  }
  const input = { modules, rows };
  const node = await measure(input);
  const browser = await chromium.launch();
  try {
    const page = await browser.newPage({ serviceWorkers: 'block' });
    await page.route('**/*', route => route.abort());
    const chrome = await page.evaluate(measure, input);
    const system = { cpu: cpus()[0].model, node: process.version, chromium: browser.version() };
    const result = { system, revisions, counters, profiles, node, chrome };
    writeFileSync(words ? 'out/words-profile.json' : 'out/profile.json', JSON.stringify(result, null, 2) + '\n');
    console.log(names.join(' '));
    for (const row of [...node, ...chrome]) console.log(row.bytes,
      ...names.map(k => [...row.samples[k]].sort((a,b) => a-b)[3].toFixed(2)));
  } finally {
    await browser.close();
  }
}
