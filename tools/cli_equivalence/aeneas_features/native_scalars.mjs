// The pinned corpus contains ordinary top-level functions on primitive
// Rust values. Compare every branch input with a native, checked build.
import assert from 'node:assert/strict';
import {save} from '../../cli_parity/checks.mjs';

const edges = {
  // Exercise direct and mutual recursion without depending on a host's
  // stack limit. Ordinary non-recursive arithmetic retains full-width inputs.
  code: [0, 1, 2, 3, 7, 8, 9, 99, 255, 0x80000000, 0xfffffffe, 0xffffffff],
  depth: [0, 1, 2, 3, 7, 31, 32, 63, 127, 255, 511],
  bytes: [[], [0], [10], [255], [0, 10, 255], [10, 35, 10]].map(b => Uint8Array.from(b)),
  bool: [false, true],
  u32: [0, 1, 2, 3, 7, 31, 32, 255, 65535, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff],
  i32: [-0x80000000, -65536, -32, -1, 0, 1, 2, 7, 31, 32, 65535, 0x7fffffff]
};

// The harness only serializes actual Rust fields. It never derives a
// field from a JS argument, even for the value that has not been changed.
function printer(result) {
  switch (result) {
    case 'Empty': case 'OtherEmpty': case 'EmptyAlias':
      return 'Ok(_) => println!("{{}}"),';
    case 'Wrapped':
      return 'Ok(v) => println!(r#"{{"empty":{{}},"other":{{}},"value":{}}}"#, v.value),';
    case 'Option<u32>': case 'Option<bool>':
      return 'Ok(Some(v)) => println!(r#"{{"value":{}}}"#, v), Ok(None) => println!("null"),';
    case 'Vec<Task>':
      return 'Ok(v) => { assert!(v.is_empty()); println!("[]"); },';
    case 'Model':
      return 'Ok(v) => { assert!(v.tasks.is_empty()); println!(r#"{{"tasks":[]}}"#); },';
    case 'Output':
      return 'Ok(v) => println!(r#"{{"numbers":{:?},"owned":{{"tag":{},"values":{:?}}}}}"#, v.numbers, v.owned.tag, v.owned.values),';
    case 'Saved':
      return 'Ok(v) => println!(r#"{{"count":{},"items":{:?}}}"#, v.count, v.items),';
    case 'Datum':
      return 'Ok(v) => println!(r#"{{"n":{}}}"#, v.n),';
    case 'Keyword':
      return 'Ok(v) => println!(r#"{{"type":{},"default":{}}}"#, v.r#type, v.r#default),';
    case 'Snapshot': {
      const keys = ['before', 'after', 'alias'];
      const format = keys.map(k => '"' + k + '":{{"count":{},"enabled":{}}}').join(',');
      const fields = keys.flatMap(k => ['v.' + k + '.count', 'v.' + k + '.enabled']);
      return 'Ok(v) => println!(r#"{{' + format + ',"observed":{}}}"#, ' + fields.join(', ') + ', v.observed),';
    }
    default: return 'Ok(v) => println!("{v:?}"),';
  }
}

export function nativeRows(f, file, source, names, fixture) {
  const rows = new Map(), lines = ['pub mod input;', 'fn main() {',
    '    std::panic::set_hook(Box::new(|_| {}));'];
  // Only the finite inputs and the calls are constructed here. The
  // original program is compiled directly as the input module.
  for (const [, name, params, result] of source.matchAll(/(?:^|(?<=\}) )pub fn (\w+)\(([^)]*)\)(?:\s*->\s*(\w+(?:<\w+>)?|\(\)))?\s*\{/gm)) {
    if (!names.includes(name)) continue;
    const types = params === '' ? [] : params.split(/,\s*/).map(p => {
      const match = p.match(/^(?:mut )?\w+:\s*(bool|u32|i32|&\[u8\])$/);
      assert(match, name + ': ' + p);
      if (['numeric_enum', 'try_from_enum'].includes(fixture) && p === 'code: u32') return 'code';
      if (fixture === 'call_frontend_fixture' && ['even', 'odd', 'triangular'].includes(name)) {
        assert.equal(params, 'n: u32');
        return 'depth';
      }
      return match[1] === '&[u8]' ? 'bytes' : match[1];
    });
    const inputs = types.reduce((a, type) => a.flatMap(xs => edges[type].map(v => [...xs, v])), [[]]);
    assert(!rows.has(name));
    rows.set(name, inputs);
    const vars = types.map((_, i) => 'arg' + i);
    for (const [i, type] of types.entries()) {
      const values = type === 'bytes' ? edges.bytes.map(b => '&[' + b.join(', ') + '][..]') : edges[type];
      lines.push('    for ' + vars[i] + ' in [' + values.join(', ') + '] {');
    }
    lines.push('    match std::panic::catch_unwind(|| input::' + name + '(' + vars.join(', ') + ')) {',
      '        ' + printer(result), '        Err(_) => println!("panic"),', '    }');
    for (const _ of types) lines.push('    }');
  }
  assert.deepEqual([...rows.keys()], names);
  lines.push('}');
  const result = file('native');
  const src = file('native.rs');
  save(src, lines.join('\n') + '\n');
  f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on', src, '-o', result]);
  const answers = f.run('answers', result, []).trimEnd().split('\n');
  let at = 0;
  for (const [name, inputs] of rows) {
    rows.set(name, inputs.map(args => {
      const expected = answers[at++];
      return {args, expected: expected === 'panic' ? {args, failure: ['Error', 'Rust panic']} :
        {args, result: expected === '()' ? undefined : JSON.parse(expected), alias: -1}};
    }));
  }
  assert.equal(at, answers.length);
  return rows;
}
