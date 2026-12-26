import assert from 'node:assert/strict';
import {join} from 'node:path';
import {read,run,save,success} from '../cli_parity/checks.mjs';
import {requireLeanRejection} from '../lean_rejection.mjs';

// Execute the unmodified reference tests against both sets of files. Keep
// text mismatches as separate, visible blockers even after values agree.
export function verifyNative({work,dir,inputs,files}) {
  const tools=join(work,'reference/tools');
  const fixtures=join(work,'fixtures');
  const report={comparisons:{},sourceGaps:[]};
  for (const side of ['before','after']) {
    const module=id=>files[id][side];
    const check=(name,...args)=>run(process.execPath,[join(tools,name+'.mjs'),...args]);
    const results=report.comparisons[side]={};
    for (const name of ['signed_float','bit_ops','wrapping_checked','payload_enum','result_try','branching']) {
      results[name]=success(check(name,join(fixtures,name),module(name)),name).trim();
    }
    success(check('checked_add',module('checked_add')),'checked_add');
    for (const [name,compact] of [['numeric_enum','numeric_enum-compact'],['try_from_enum','try_from_enum_compact']]) {
      const args=['--input-type=module','-e',read(join(fixtures,name+'.js')),module(name),module(compact)];
      success(run(process.execPath,args),name);
    }
    const scanner=check('scanner',join(inputs,'scanner-native'),module('scanner-host'),module('scanner-default'),
      join(inputs,'scalar.mjs'),module('scanner-readable'),join(inputs,'scalar-add.mjs'));
    const generic=check('generics',join(fixtures,'generics'),module('generics'));
    if (side==='before') {
      results.scanner=success(scanner,'reference scanner').trim();
      results.generics=success(generic,'reference generics').trim();
    } else {
      assert.match(scanner.stdout,/agree on 151 chunkings/);
      for (const [label,result,marker] of [
        ['scanner',scanner,String.raw`/while \(offset < chunk.length\)/`],
        ['generics',generic,'0 !== 3'],
      ]) {
        requireLeanRejection(result,label,'AssertionError [ERR_ASSERTION]');
        assert(result.stderr.includes(marker));
        assert(result.stderr.includes(label+'.mjs:'+(label==='scanner'?69:54)+':'));
        save(join(dir,label+'.stderr'),result.stderr);
        report.sourceGaps.push({label,marker,status:result.status});
      }
    }
    // The inline source assertions in reference/tools/verify.py require
    // private names and specific switch counts after compilation/bundling.
    for (const [file,name,count] of [
      [module('numeric_enum-compact'),'respond',1],
      [module('numeric_enum-compact'),'respond_remapped',2],
      [module('numeric_enum-compact'),'respond_checked',2],
      [module('try_from_enum_compact'),'classify',1],
      [join(dir,'revised',side==='before'?'legacy':'shared','dist/todo-app.mjs'),'select_filters',1],
    ]) {
      // The frozen reference still emits $rust_ names; the shared route
      // must not alias either spelling of the default emitter's internals.
      const prefix=side==='before'?'rust_':'(?:rust_|f_)';
      const match=read(file).match(new RegExp('^function \\$'+prefix+name+'\\([^\\n]*\\) \\{\\n(.*?)^\\}','ms'));
      if (side==='before') {
        assert(match,name);
        assert.equal(match[1].split('switch (').length-1,count);
        if (name==='classify') assert(!match[1].includes('try_from'));
      } else {
        assert(!match,name+' private-name probe changed');
        report.sourceGaps.push({label:name,missing:'$rust_'+name,expectedSwitches:count});
      }
    }
  }
  return report;
}
