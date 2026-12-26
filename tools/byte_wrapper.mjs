// Vetch experimental frontend for trusted rustc output. The input is the
// pinned compiler's optimized, scalar, little-endian LLVM IR for a single
// fn(&[u8]) -> [u8; N]. Only the configured block ABI may leave this module.
// Reject instructions outside this straight-line/forward-branch subset.
import { llbcDecls, llbcPath } from './llbc.mjs';
import { readFileSync, writeFileSync } from 'node:fs';
import { basename } from 'node:path';
import { pathToFileURL } from 'node:url';

function requireShape(condition, message) {
  if (!condition) throw new Error('byte wrapper: ' + message);
}

// Remove parameter attributes (some have their own comma-separated arguments).
function argumentsOf(text) {
  const args = [];
  let depth = 0, start = 0;
  for (let i = 0; i <= text.length; i++) {
    if (text[i] === '(') depth++;
    if (text[i] === ')') depth--;
    if (depth === 0 && (text[i] === ',' || i === text.length)) {
      const arg = text.slice(start, i).trim();
      args.push([arg.split(' ')[0], arg.split(' ').at(-1)]);
      start = i + 1;
    }
  }
  requireShape(depth === 0, 'unbalanced call');
  return args;
}

function literalBytes(str, length) {
  const bytes = [];
  for (let i = 0; i < str.length; i++) {
    if (str[i] === '\\') {
      const pair = str.slice(i + 1, i + 3);
      requireShape(/^[A-Fa-f0-9]{2}$/.test(pair), 'unsupported byte escape');
      bytes.push(parseInt(pair, 16));
      i += 2;
    } else bytes.push(str.charCodeAt(i));
  }
  requireShape(bytes.length === Number(length), 'invalid constant size');
  return bytes;
}

function runtime(words, stride) {
  return `function view(p) { return new DataView(p.buffer, p.byteOffset, p.byteLength); }
function offset(p, n) {
  if (n < 0n || n > BigInt(p.length)) throw new RangeError("invalid byte offset");
  return p.subarray(Number(n));
}
function swap(x, n) {
  let y = 0n;
  for (let i = 0; i < n; i++, x >>= 8n) y = (y << 8n) | (x & 255n);
  return y;
}
function blocks(state, data, count) {
  const length = Number(count);
  if (length * ${stride} > data.length) throw new RangeError("invalid block count");
  const v = view(state);
  const words = Uint32Array.from({length: ${words}}, (_, i) => v.getUint32(i * 4, true));
  const input = Array.from({length}, (_, i) => data.subarray(i * ${stride}, (i + 1) * ${stride}));
  kernel(words, input);
  words.forEach((word, i) => v.setUint32(i * 4, word, true));
}`;
}

// Validate the selected LLBC body separately from the rustc call site. The
// binding still asserts semantic equivalence between two Rust functions.
function checkKernel(llbc, path, words, stride) {
  const functions = llbcDecls(llbc.translated.fun_decls).filter(fn =>
    fn && llbcPath(fn.item_meta.name).map(id => id.Ident?.[0]).join('::') === path);
  const signature = functions[0]?.signature;
  const unit = signature?.output.Untagged.Adt;
  requireShape(!llbc.has_errors && functions.length === 1 && signature.abi === 'Rust' &&
    !signature.is_unsafe && !signature.is_variadic && signature.inputs.length === 2 &&
    unit?.builtin === 'Tuple' && unit.generics.types.length === 0, 'invalid kernel signature');
  const [state, blocks] = signature.inputs.map(t => t.Untagged.Ref);
  function isArray(t, width, n) {
    const array = t?.Untagged.Array;
    const len = array?.[1].Untagged.kind?.Integer?.Unsigned;
    return array?.[0].Untagged.Scalar?.Integer?.Unsigned === width &&
      len?.[0] === 'Usize' && len[1] === String(n);
  }
  requireShape(state?.[2] === 'Mut' && isArray(state[1], 'U32', words) &&
    blocks?.[2] === 'Shared' && isArray(blocks[1].Untagged.Slice?.[0], 'U8', stride),
    'kernel does not match block layout');
}

export function lower(ir, bindings, blockFile, llbc) {
  const { entry, external, state_words: words, block_bytes: stride } = bindings.byte_wrapper;
  const validName = s => typeof s === 'string' && /^[a-zA-Z_][a-zA-Z_0-9]*$/.test(s);
  const root = bindings.dependency_root.split('::');
  const symbol = external.split('::');
  requireShape(validName(entry) && !['then','view','offset','blocks','swap','kernel','Uint8Array','BigInt','Number','DataView','Array','Uint32Array','Error','TypeError','RangeError'].includes(entry) &&
    root.every(validName) && symbol.every(validName) &&
    symbol[0] === root[0] && !bindings.exports, 'invalid linkage');
  requireShape([words, stride].every(n => Number.isSafeInteger(n) && n > 0 && n <= 65536),
    'invalid block layout');
  checkKernel(llbc, bindings.dependency_root, words, stride);
  const suffix = symbol.map(part => part.length + part).join('');
  const callee = new RegExp('^_R(?:Nv)+NtCs[a-zA-Z0-9]*_' + suffix + '$');
  const declaration = ir.split('\n').find(line =>
    line.startsWith('declare void @') && callee.test(line.slice(14, line.indexOf('('))));
  requireShape(declaration?.includes('dereferenceable(' + words * 4 + '), ptr ') &&
    declaration.includes(' readonly '), 'missing block declaration or invalid state size');
  const definitions = [...ir.matchAll(/^define .*$/gm)];
  const header = definitions[0]?.[0];
  requireShape(definitions.length === 1 && header.startsWith('define void @' + entry + '(')
    && /^target datalayout = "e-/m.test(ir), 'expected a single little-endian entry');
  const size = header.match(/sret\(\[(\d+) x i8\]\)/)?.[1];
  const params = argumentsOf(header.slice(header.indexOf('(') + 1, header.indexOf(') unnamed_addr')));
  requireShape(size && header.includes(') unnamed_addr') && params.map(p => p[0]).join() === 'ptr,ptr,i64' &&
    header.includes(' readonly '), 'expected fixed byte result and shared byte slice');
  const source = [`// Generated by Vetch from optimized rustc IR.
import { ${root.at(-1)} as kernel } from ${JSON.stringify('./' + blockFile)};
${runtime(words, stride)}
export function ${entry}(message) {
  if (!(message instanceof Uint8Array)) throw new TypeError("Expected a Rust byte slice");
  const result = new Uint8Array(${size});`];
  const values = new Map(params.map(([,p],i) =>
    [p, ['result', 'new Uint8Array(message.buffer, message.byteOffset, message.length)', 'BigInt(message.length)'][i]]));
  for (const [, id, n, data] of ir.matchAll(/^(@\w+) = private unnamed_addr constant \[(\d+) x i8\] c"(.*)", align \d+$/gm)) {
    const local = 'constant' + values.size;
    source.push(`  const ${local} = Uint8Array.of(${literalBytes(data, n)});`);
    values.set(id, local);
  }
  const val = x => {
    if (/^-?\d+$/.test(x)) return '(' + BigInt(x) + 'n)';
    requireShape(values.has(x), 'unknown operand ' + x);
    return values.get(x);
  };
  const body = ir.slice(ir.indexOf(header) + header.length).split('\n}')[0]
    .split('\n').map(s => s.split(';')[0].split(', !')[0].trim()).filter(Boolean);
  const labels = body.filter(s => s.endsWith(':')).map(s => '%' + s.slice(0,-1));
  const code = [];
  let current = -1, terminated = true, linked = false;
  const target = label => {
    const id = labels.indexOf(label);
    requireShape(id > current, 'missing label or back edge');
    return id;
  };
  function call(type, name, raw) {
    if (/^llvm\.(lifetime\.(start|end)\.p0|experimental\.noalias\.scope\.decl)$/.test(name))
      return '';
    const args = argumentsOf(raw);
    const types = args.map(a => a[0]).join();
    const [x,y,z] = args.slice(0,3).map(a => val(a[1]));
    if (type === 'void' && types === 'ptr,ptr,i64' && callee.test(name)) {
      linked = true;
      return `blocks(${x}, ${y}, ${z})`;
    }
    if (name === 'llvm.assume' && types === 'i1') return `if (!${x}) throw Error("invalid assumption")`;
    if (name === 'llvm.memset.p0.i64' && types === 'ptr,i8,i64,i1' && args[3][1] === 'false')
      return `offset(${x}, ${z}), ${x}.fill(Number(${y}), 0, Number(${z}))`;
    if (name === 'llvm.memcpy.p0.p0.i64' && types === 'ptr,ptr,i64,i1' && args[3][1] === 'false')
      return `offset(${y}, ${z}), ${x}.set(${y}.subarray(0, Number(${z})))`;
    if (['i32','i64'].includes(type) && name === 'llvm.bswap.' + type && types === type)
      return `swap(${x}, ${Number(type.slice(1))/8})`;
    throw Error('unsupported call ' + name);
  }
  const access = {8:'Uint8',32:'Uint32',64:'BigUint64'};
  function instruction(op) {
    let m;
    if ((m = op.match(/^alloca \[(\d+) x i8\], align \d+$/))) return `new Uint8Array(${m[1]})`;
    if ((m = op.match(/^getelementptr (?:inbounds )?(?:nuw )?i8, ptr (\S+), i64 (\S+)$/)))
      return `offset(${val(m[1])}, ${val(m[2])})`;
    if ((m = op.match(/^load i(8|32|64), ptr (\S+), align \d+$/)))
      return `BigInt(view(${val(m[2])}).get${access[m[1]]}(0, true))`;
    if ((m = op.match(/^store i(8|32|64) (\S+), ptr (\S+), align \d+$/))) {
      const v = val(m[2]);
      return `view(${val(m[3])}).set${access[m[1]]}(0, ${m[1] === '64' ? v : 'Number(' + v + ')'}, true)`;
    }
    if ((m = op.match(/^(?:tail )?call (void|i32|i64) @([\w.]+)\((.*)\)$/))) return call(...m.slice(1));
    if ((m = op.match(/^icmp (?:samesign )?(ult|eq) i(8|64) (\S+), (\S+)$/)))
      return `BigInt.asUintN(${m[2]}, ${val(m[3])}) ${m[1] === 'eq' ? '===' : '<'} BigInt.asUintN(${m[2]}, ${val(m[4])})`;
    if ((m = op.match(/^(and|or|xor|shl|lshr) (?:nuw )?(?:nsw )?(?:disjoint )?i64 (\S+), (\S+)$/))) {
      const operator = {and:'&', or:'|', xor:'^', shl:'<<', lshr:'>>'}[m[1]];
      return `BigInt.asUintN(64, BigInt.asUintN(64, ${val(m[2])}) ${operator} ${val(m[3])})`;
    }
    if ((m = op.match(/^trunc (?:nuw )?(?:nsw )?i64 (\S+) to i8$/))) return `BigInt.asUintN(8, ${val(m[1])})`;
    if ((m = op.match(/^zext (?:nneg )?i8 (\S+) to i64$/))) return `BigInt.asUintN(8, ${val(m[1])})`;
    if ((m = op.match(/^phi i64 \[ (\S+), (\S+) \], \[ (\S+), (\S+) \]$/))) {
      const a = labels.indexOf(m[2]), b = labels.indexOf(m[4]);
      requireShape(a >= 0 && b >= 0 && a < current && b < current, 'invalid phi');
      return `previous === ${a} ? ${val(m[1])} : ${val(m[3])}`;
    }
    terminated = true;
    if (op === 'ret void') return 'return result';
    if ((m = op.match(/^br label (\S+)$/))) return `previous = pc; pc = ${target(m[1])}; continue`;
    if ((m = op.match(/^br i1 (\S+), label (\S+), label (\S+)$/)))
      return `previous = pc; pc = ${val(m[1])} ? ${target(m[2])} : ${target(m[3])}; continue`;
    throw Error('unsupported wrapper instruction ' + op);
  }
  const locals = [];
  for (const line of body) {
    if (line.endsWith(':')) {
      requireShape(terminated, 'unterminated block');
      code.push(`    case ${++current}:`);
      terminated = false;
      continue;
    }
    requireShape(!terminated, 'instruction outside a block');
    const [dest, op] = line.split(' = ');
    const expr = instruction(op ?? dest);
    if (!expr) continue;
    if (op) {
      const variable = 'v' + locals.length;
      locals.push(variable);
      values.set(dest, variable);
      code.push(`      ${variable} = ${expr};`);
    } else code.push(`      ${expr};`);
  }
  requireShape(linked && terminated && locals.length, 'missing block call or terminator');
  source.push('  let pc = 0, previous, ' + locals.join(', ') + ';', '  while (true) switch (pc) {',
    ...code, '  }', '}', '');
  return { code: source.join('\n'), types: `export function ${entry}(message: Uint8Array): Uint8Array;\n` };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [ir, config, blocks, output] = process.argv.slice(2);
  const llbc = JSON.parse(readFileSync(blocks.replace(/\.mjs$/, '.llbc'), 'utf8'));
  const { code, types } = lower(readFileSync(ir, 'utf8'), JSON.parse(readFileSync(config, 'utf8')),
    basename(blocks), llbc);
  writeFileSync(output, code);
  writeFileSync(output.replace(/\.mjs$/, '.d.mts'), types);
}
