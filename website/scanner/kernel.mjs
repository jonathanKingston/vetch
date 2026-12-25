export const capacity = 65_536;
const validU32 = value => Number.isInteger(value) && value >= 0 && value <= 0xffffffff;
const factories = {
  js: async () => (await import('../dist/scanner.mjs')).scan,
  'js-vm': async () => (await import('./scanner-js-vm.mjs')).scan,
  'wasm-vm': async () => (await import('./scanner-wasm-vm.mjs')).scan,
  wasm: async () => {
    const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL('scanner.wasm', import.meta.url)));
    const { memory, input, scan_chunk } = instance.exports;
    const view = new Uint8Array(memory.buffer, input(), capacity);
    return (chunk, phase, headings) => {
      view.set(chunk);
      let state;
      try { state = scan_chunk(chunk.length, phase, headings); }
      catch { throw new Error('Rust panic'); }
      return { phase: Number((state >> 32n) & 0xffffffffn), headings: Number(state & 0xffffffffn) };
    };
  },
};
const cache = new Map();
export async function loadScanner(mode) {
  if (!Object.hasOwn(factories, mode)) throw new RangeError('Unknown scanner mode');
  if (!cache.has(mode)) cache.set(mode, factories[mode]().catch(error => { cache.delete(mode); throw error; }));
  const scan = await cache.get(mode);
  return (chunk,phase,headings) => {
    if (!(chunk instanceof Uint8Array)) throw new TypeError('Expected a Rust byte slice');
    if (chunk.length > capacity) throw new RangeError('Chunk exceeds 65,536 bytes');
    if (!validU32(phase) || !validU32(headings)) throw new RangeError('Expected a Rust u32');
    return scan(chunk,phase,headings);
  };
}
