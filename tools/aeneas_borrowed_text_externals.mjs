// Fill the pinned Aeneas split-file external template with checked text definitions.
import assert from 'node:assert/strict';

const bindings = [
  ['core::str::{str}::is_empty', 'core.str.Str.is_empty', 'Str', 'Bool', 'isEmpty'],
  ['core::str::{str}::trim', 'core.str.Str.trim', 'Str', 'Str', 'trim'],
  ["alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from",
    'alloc.string.String.Insts.CoreConvertFromShared0Str.from', 'Str', 'String', 'toOwned'],
];
const viewBinding = ['alloc::string::{alloc::string::String}::as_str',
  'alloc.string.String.as_str', 'String', 'Str', 'borrowOwned'];
const escape = value => value.replace(/[.*+?^{}$()|[\]\\]/g, '\\$&');

export function bindBorrowedText(template, {ownedView = false, directReplace = false} = {}) {
  assert.equal(template.split('public import Aeneas\n').length, 2);
  let source = template;
  const selected = ownedView ? [...bindings, viewBinding] : [...bindings];
  if (directReplace) selected.push(['alloc::str::{str}::replace', 'alloc.str.Str.replace',
    'Str → Str → Str', 'String', 'replace']);
  for (const [rustName, leanName, input, result, model] of selected) {
    const declaration = new RegExp(
      '(@\\[rust_fun\\s+"' + escape(rustName) + '"\\]\\s*)axiom ' +
      escape(leanName) + '\\s*:\\s*' + input + ' → Result ' + result + '$', 'gm',
    );
    const rustAttribute = new RegExp('@\\[rust_fun\\s+"' + escape(rustName) + '"\\]', 'g');
    const leanDeclaration = new RegExp('^axiom ' + escape(leanName) + '\\b', 'gm');
    const rustMatches = [...template.matchAll(rustAttribute)].length;
    const leanMatches = [...template.matchAll(leanDeclaration)].length;
    if (rustMatches === 0 && leanMatches === 0) continue;
    assert.equal(rustMatches, 1, 'pinned external Rust name ' + rustName);
    assert.equal(leanMatches, 1, 'pinned external Lean name ' + leanName);
    assert.equal([...template.matchAll(declaration)].length, 1, 'pinned external declaration ' + rustName);
    source = source.replace(declaration, (_, attribute) =>
      attribute + 'def ' + leanName + ' : ' + input + ' → Result ' + result + ' := AeneasBorrowedText.' + model);
  }
  return source === template ? source :
    source.replace('public import Aeneas\n', 'public import Aeneas\npublic import AeneasBorrowedText\n');
}
