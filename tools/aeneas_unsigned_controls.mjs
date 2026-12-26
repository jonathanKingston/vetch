// Harness controls, not compiler admission or kernel proof evidence by themselves.
import assert from 'node:assert/strict';
import {requireKernelFalseClaim,requireAeneasExporterRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {mutateCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireAbsent,replaceUnique} from './record_rejection_checks.mjs';
export const unsignedRefusals={
 unsupported_add:{kind:'shift-width'},
 unsupported_usize:{kind:'erased-nominal',declaration:'Aeneas.Std.Usize'},
 unsupported_signed:{kind:'erased-nominal',declaration:'Aeneas.Std.I32'},
};
export function runUnsignedRefusal(name,paths,invoke){
 assert(Object.hasOwn(unsignedRefusals,name),'Unknown unsigned refusal');
 requireAbsent(paths,'Unsigned refusal '+name+' before');
 const result=invoke();
 requireAeneasExporterRejection(result,'Unsigned refusal '+name,unsignedRefusals[name]);
 requireAbsent(paths,'Unsigned refusal '+name+' after');
 return result;
}
export function wrongUnsignedLiteral(json){
 return replaceUnique(json,'["byte_literal",255]','["byte_literal",254]','Unsigned literal byte mutation');
}
export function forgeUnsignedCast(certificate,json){
 const from='["cast","u8",["param",0]]',to='["cast","u32",["param",0]]';
 assert(json.includes(from),'Unsigned cast JSON missing');
 const changed=mutateCertificate(certificate,'(.cast .u8 (.param 0))','(.cast .u32 (.param 0))',from,to);
 const document=json.replaceAll(from,to);assert.notEqual(document,json);
 return {certificate:changed,json:document,byteOnly:withoutSourceProofs(changed)};
}
export function checkUnsignedWhole(result,certificate,json){
 return requireClosedCompletion(result,certificate,'Unsigned whole source/byte certificate',JSON.parse(json).functions.length);
}
export function checkUnsignedBytes(result,certificate,json){
 return requireClosedCompletion(result,certificate,'Unsigned coherent byte-only certificate',JSON.parse(json).functions.length,'callee-only');
}
export function checkUnsignedFalseClaim(result){
 return requireKernelFalseClaim(result,'Forged fixed-width source/byte certificate');
}
