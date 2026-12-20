export const names = ['make', 'into_record'];
export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('unexpected owned literal exports');
  const [text, field] = native.trim().split('\n').map(hex => {
    if (!/^(?:[0-9a-f]{2})+$/.test(hex)) throw Error('invalid native bytes');
    return new TextDecoder('utf-8', {fatal: true}).decode(Uint8Array.from(hex.match(/../g), b => parseInt(b, 16)));
  });
  if (text !== field || text !== 'a\0"\né😀') throw Error('original literal changed');
  const first = api.into_record();
  if (api.make() !== text || first.title !== field || Object.keys(first).join() !== 'title')
    throw Error('owned literal mismatch');
  first.title = 'edited';
  const second = api.into_record();
  if (second === first || second.title !== field || first.title !== 'edited' || api.make() !== text)
    throw Error('fresh result retained an alias');
  return {valid: 4, histories: 1};
}
