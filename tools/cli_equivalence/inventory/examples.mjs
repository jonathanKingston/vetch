import assert from 'node:assert/strict';
import ts from 'typescript-legacy-parser';

export function example(t,seed) {
  if(ts.isParenthesizedTypeNode(t)) return example(t.type,seed);
  if(ts.isLiteralTypeNode(t)) {
    if(t.literal.kind===ts.SyntaxKind.NullKeyword) return null;
    if(ts.isStringLiteral(t.literal)) return t.literal.text;
    if(ts.isNumericLiteral(t.literal)) return Number(t.literal.text);
  }
  if(ts.isUnionTypeNode(t)) return example(t.types[seed%t.types.length],seed);
  if(ts.isTypeLiteralNode(t)) {
    const entries=t.members.map((member,i)=>{
      assert(ts.isPropertySignature(member));
      return [member.name.text,example(member.type,seed+i)];
    });
    return Object.fromEntries(entries);
  }
  if(ts.isTypeReferenceNode(t)) {
    if(t.typeName.text==='Uint8Array') return seed%3===0?new Uint8Array():Uint8Array.of(10,seed,255);
    if(t.typeName.text==='Array') return Array.from({length:seed%3},(_,i)=>example(t.typeArguments[0],seed+i));
  }
  if(t.kind===ts.SyntaxKind.UndefinedKeyword) return undefined;
  if(t.kind===ts.SyntaxKind.NumberKeyword) return seed%5;
  if(t.kind===ts.SyntaxKind.BooleanKeyword) return seed%2!==0;
  if(t.kind===ts.SyntaxKind.StringKeyword) return seed%2?'é\u0000🙂':'';
  assert.fail('unmodeled declaration '+t.getText());
}
