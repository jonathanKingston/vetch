export const names = ['run'];

export function check(api, native) {
  if (Object.keys(api).join() !== 'run') throw Error('unexpected text choice exports');
  const rows = native.trim().split('\n').map(line => JSON.parse(line));
  if (rows.length !== 2 || rows[0][0] !== false || rows[1][0] !== true) throw Error('missing alternatives');
  for (const [flag, value] of rows) {
    if (api.run(flag) !== value) throw Error('promoted choice disagrees with Rust');
  }
  const wrong = [0, 1, 0n, 'true', null, undefined, {}, [], new Boolean(true)];
  for (const flag of wrong) {
    try { api.run(flag); } catch (error) {
      if (error.constructor === TypeError && error.message === 'Expected a Rust bool') continue;
      throw error;
    }
    throw Error('expected checked boolean');
  }
  return {valid: rows.length, malformed: wrong.length};
}
