// Build-only: replay the checked-in Life programs. The atlas needs no client script.
import {readFile, writeFile} from 'node:fs/promises';
import assert from 'node:assert/strict';
import {evolve, labels, loadEngine} from './engine.mjs';
const location = new URL('./', import.meta.url);
globalThis.fetch = async input => {
  const asset = new URL(input, location);
  if (asset.protocol !== 'file:' || new URL('.', asset).href !== location.href ||
      !['life.wasm', 'life.bin', 'interpreter.wasm'].includes(asset.pathname.split('/').pop())) {
    throw Error('Atlas only reads its three local engine assets');
  }
  return new Response(await readFile(asset), {
    headers: {'Content-Type': asset.pathname.endsWith('.wasm') ? 'application/wasm' : 'application/octet-stream'},
  });
};
const engines = await Promise.all(Object.keys(labels).map(loadEngine));
const w = 20, h = 14;
const patterns = [
  ['Toad', 'A two-generation oscillator: two rows become two bent arms.', 2,
    [[1,0],[2,0],[3,0],[0,1],[1,1],[2,1]]],
  ['Beacon', 'Two corner cells disappear, then come back. The two blocks stay put.', 2,
    [[0,0],[1,0],[0,1],[1,1],[2,2],[3,2],[2,3],[3,3]]],
  ['Glider', 'After four generations it has the same shape, one square down and right.', 4,
    [[1,0],[2,1],[0,2],[1,2],[2,2]]],
];
const cells = b => [...b.entries()].filter(([, alive]) => alive).map(([i]) => i);
const diagrams = [];
for (const [title, caption, steps, seed] of patterns) {
  const initial = new Uint8Array(w*h);
  for (const [x,y] of seed) initial[(y+5)*w+x+7] = 1;
  let board = initial;
  const frames = [];
  for (let n = 0; n <= steps; n++) {
    const dots = cells(board);
    const marks = dots.map(i => `M${i%w},${Math.floor(i/w)}h1v1h-1z`).join('');
    frames.push(`<figure><svg viewBox="0 0 ${w} ${h}" aria-hidden="true"><path d="${marks}"/></svg><figcaption>Generation ${n} · ${dots.length} live</figcaption></figure>`);
    if (n === steps) break;
    const next = engines.map(engine => {
      const out = new Uint8Array(w*h);
      evolve(engine,board,out,w,h);
      return out;
    });
    for (const other of next.slice(1)) assert.deepEqual(next[0],other, `${title}, generation ${n+1}`);
    board = next[0];
  }
  assert.deepEqual(cells(board), cells(initial).map(i => i + (title === 'Glider' ? w+1 : 0)));
  diagrams.push(`<details${title === 'Glider' ? ' open' : ''}><summary>${title}</summary><p>${caption}</p><div class="frames">${frames.join('')}</div></details>`);
}
const html = `<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none'">
<title>Pattern atlas · Vetch</title><link rel="stylesheet" href="life.css"><link rel="stylesheet" href="atlas.css">
<main><nav><a href="./">Game of Life</a><a href="../">Vetch</a></nav><header><h1>Pattern atlas</h1><p>Follow two oscillators and a travelling pattern one generation at a time. All four Life engines agreed on every square shown here.</p></header>
<section class="atlas" aria-label="Life patterns">${diagrams.join('\n')}</section></main></html>\n`;
if (process.argv[2] === '--check') assert.equal(html, await readFile(new URL('atlas.html',location),'utf8'));
else await writeFile(new URL('atlas.html', location),html);
