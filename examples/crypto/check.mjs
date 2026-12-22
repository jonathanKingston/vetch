import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { cpus, platform, arch, release } from 'node:os';
import { chromium } from 'playwright';
import { cases, workloads } from './fixtures.mjs';
import { suite } from './suite.mjs';

const bench = process.argv.includes('--bench');
const nodeOnly = process.argv.includes('--node-only');
const read = path => readFileSync(path, 'utf8');
for (const row of workloads) {
  row.iterations = ({32: 3000, 1024: 500, 65536: 12})[row.message.length / 2];
}
const binaries = {};
for (const name of ['portable', 'rustcrypto']) {
  const bytes = readFileSync('out/' + name + '.wasm');
  assert.deepEqual(WebAssembly.Module.imports(new WebAssembly.Module(bytes)), []);
  binaries[name] = bytes.toString('base64');
}
const input = { cases, workloads, binaries, bench };
const median = samples => [...samples].sort((a,b) => a-b)[3];

function native() {
  const lines = [...cases, ...(bench ? workloads : [])]
    .map(row => [row.iterations ?? 0, row.key ?? '-', row.message].join(':'));
  const proc = spawnSync('wasm/target/release/native', [], {
    input: lines.join('\n') + '\n', encoding: 'utf8',
  });
  assert.equal(proc.status, 0, String(proc.error ?? proc.stderr));
  const output = proc.stdout.trim().split('\n');
  assert.deepEqual(output.slice(0, cases.length), cases.map(row => row.expected));
  const times = output.slice(cases.length).map((line, i) => ({
    iterations: workloads[i].iterations, samples: line.trim().split(/ +/).slice(1).map(Number),
  }));
  return { checked: cases.length, times };
}

async function browser() {
  const b = await chromium.launch();
  try {
    const page = await b.newPage({ serviceWorkers: 'block' });
    const origin = 'https://fixture.invalid';
    // Fulfil only local modules from memory. No server, DNS or remote assets.
    const rejected = [];
    await page.route('**/*', route => {
      const url = new URL(route.request().url());
      if (url.origin === origin) {
        if (url.pathname === '/') return route.fulfill({ contentType: 'text/html', body: '<!doctype html>' });
        if (/^\/(suite|(out|adapters)\/[a-z]+(\.(min|blocks))?)\.mjs$/.test(url.pathname))
          return route.fulfill({ contentType: 'text/javascript', body: read(url.pathname.slice(1)) });
      }
      rejected.push(url.href);
      return route.abort();
    });
    await page.goto(origin);
    const result = await page.evaluate(async data => (await import('/suite.mjs')).suite(data), input);
    assert.deepEqual(rejected, []);
    return { version: b.version(), result };
  } finally {
    await b.close();
  }
}

const system = { cpu: cpus()[0].model, platform: platform(), arch: arch(), release: release(),
  node: process.version, v8: process.versions.v8 };
const runs = { native: { rustcrypto: native() }, node: await suite(input) };
if (!nodeOnly) {
  const { version, result } = await browser();
  system.chromium = version;
  runs.chromium = result;
}
for (const [engine, results] of Object.entries(runs)) {
  console.log(engine);
  for (const [name, { checked, times }] of Object.entries(results)) {
    assert.equal(checked, name === 'webcrypto' ? 241 : ['direct', 'llbc'].includes(name) ? 29 : 267);
    if (name === 'webcrypto') assert.equal(results[name].emptyKeyRejections, 26);
    if (bench) assert.equal(times.length, workloads.length);
    for (const [i, timing] of times.entries()) {
      if (['direct', 'llbc'].includes(name) && workloads[i].key !== undefined) assert.equal(timing, null);
      else assert.equal(timing.samples.length, 7);
    }
    console.log(name, checked, times.map(t => t === null ? '-' : median(t.samples).toFixed(3)).join(' '));
  }
}
if (bench && !nodeOnly) {
  const columns = workloads.map(r => [r.key ? 'HMAC' : 'SHA', r.message.length/2]);
  const sizes = JSON.parse(read('out/sizes.json'));
  writeFileSync('out/results.json', JSON.stringify({ system, columns, sizes, runs }, null, 2) + '\n');
}
