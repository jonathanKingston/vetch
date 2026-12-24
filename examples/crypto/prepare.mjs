import { readFileSync, writeFileSync } from 'node:fs';
import { gzipSync, brotliCompressSync, constants } from 'node:zlib';
import { buildSync } from 'esbuild';

const files = ['sjcl', 'bitArray', 'codecBytes', 'sha256', 'hmac'];
const source = files.map(name => readFileSync('node_modules/sjcl/core/' + name + '.js', 'utf8'));
writeFileSync('out/sjcl.mjs', source.join('\n') + '\nexport default sjcl;\n');

const sizes = {};
for (const name of ['sjcl', 'vetch', 'direct', 'llbc', 'binaryen', 'portable', 'rustcrypto']) {
  const wasm = name === 'portable' || name === 'rustcrypto';
  const entry = 'adapters/' + (wasm ? 'wasm' : name) + '.mjs';
  const binary = wasm ? [readFileSync('out/' + name + '.wasm')] : [];
  const { outputFiles, metafile } = buildSync({
    entryPoints: [entry], write: false, format: 'esm', bundle: true, minify: true,
    legalComments: 'none', target: 'es2022', metafile: true,
  });
  const paths = Object.keys(metafile.inputs);
  const original = paths.map(path => readFileSync(path));
  const minified = outputFiles[0].contents;
  writeFileSync('out/' + name + '.min.mjs', minified);
  function measure(parts) {
    const sum = encode => parts.reduce((n, bytes) => n + encode(bytes).length, 0);
    return {
      raw: sum(x => x), gzip: sum(x => gzipSync(x, {level: 9})),
      brotli: sum(x => brotliCompressSync(x, {params: {[constants.BROTLI_PARAM_QUALITY]: 11}})),
    };
  }
  sizes[name] = { paths, original: measure([...original, ...binary]),
    minified: measure([minified, ...binary]) };
}
writeFileSync('out/sizes.json', JSON.stringify(sizes, null, 2) + '\n');
