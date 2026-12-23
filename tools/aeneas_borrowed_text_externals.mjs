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
const textPrimitives = [
  ['alloc::string::{alloc::string::String}::new', 'alloc.string.String.new', '', 'String', 'emptyString'],
  ["alloc::string::{core::ops::arith::Add<alloc::string::String, &'0 str, alloc::string::String>}::add",
    'alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add', 'String → Str', 'String', 'appendView'],
  ['core::str::{str}::strip_prefix', 'core.str.Str.strip_prefix', 'Str → Str', '(Option Str)', 'stripPrefix'],
  ['core::str::{str}::strip_suffix', 'core.str.Str.strip_suffix', 'Str → Str', '(Option Str)', 'stripSuffix'],
  ['core::str::{str}::split_once', 'core.str.Str.split_once', 'Str → Str', '(Option (Str × Str))', 'splitOnce'],
];
const escape = value => value.replace(/[.*+?^{}$()|[\]\\]/g, '\\$&');

export function bindBorrowedText(template, {ownedView = false, directReplace = false, closedText = false} = {}) {
  assert.equal(template.split('public import Aeneas\n').length, 2);
  let source = template;
  const selected = ownedView ? [...bindings, viewBinding] : [...bindings];
  if (directReplace) selected.push(['alloc::str::{str}::replace', 'alloc.str.Str.replace',
    'Str → Str → Str', 'String', 'replace']);
  if (closedText) selected.push(...textPrimitives);
  for (const [rustName, leanName, input, result, model] of selected) {
    const signature = (input ? input + ' → ' : '') + 'Result ' + result;
    const declaration = new RegExp(
      '(@\\[rust_fun\\s+"' + escape(rustName) + '"\\]\\s*)axiom ' +
      escape(leanName) + '\\s*:\\s*' + escape(signature) + '$', 'gm',
    );
    const rustAttribute = new RegExp('@\\[rust_fun\\s+"' + escape(rustName) + '"\\]', 'g');
    const leanDeclaration = new RegExp('^axiom ' + escape(leanName) + '\\b', 'gm');
    const rustMatches = [...template.matchAll(rustAttribute)].length;
    const leanMatches = [...template.matchAll(leanDeclaration)].length;
    if (!closedText && rustMatches === 0 && leanMatches === 0) continue;
    assert.equal(rustMatches, 1, 'pinned external Rust name ' + rustName);
    assert.equal(leanMatches, 1, 'pinned external Lean name ' + leanName);
    assert.equal([...template.matchAll(declaration)].length, 1, 'pinned external declaration ' + rustName);
    source = source.replace(declaration, (_, attribute) =>
      attribute + 'def ' + leanName + ' : ' + signature + ' := AeneasBorrowedText.' + model);
  }
  const library = closedText ? 'AeneasTextPrimitives' : 'AeneasBorrowedText';
  return source === template ? source :
    source.replace('public import Aeneas\n', 'public import Aeneas\npublic import ' + library + '\n');
}
