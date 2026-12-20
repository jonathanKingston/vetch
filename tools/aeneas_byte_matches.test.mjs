// Static preparation checks only: no Lean, Rust extraction or JS semantic claims.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=name=>readFileSync(new URL('../'+name,import.meta.url),'utf8');
test('ordinary and loop matcher paths share checked width, tags and shape',()=>{
 const exporter=read('proof/ExportAeneasScalar.lean');
 for(const needle of ['let ty ← matcherScalar discrType','checkMatcherSubject ctx subject ty','AeneasScalarMatcher.requireShape matcher.numParams matcher.numDiscrs matcher.remaining.size matcher.alts.size','AeneasScalarMatcher.patternLiteral ty pattern','(some (subject,ty) :: ctx)'])assert.equal(exporter.split(needle).length-1,2,needle);
 assert(!exporter.includes('some (subject,.u32)'));
 assert.equal(exporter.split('isDefEq binderType discrType').length-1,2);
 assert.equal(exporter.split('expected exhaustive').length-1,2);
});
test('raw tag width/range checks precede byte/word construction',()=>{
 const helper=read('proof/AeneasScalarMatcher.lean');
 assert(helper.includes('e.getAppArgs[0]! == mkConst kind'));
 assert(helper.includes('(← naturalLiteral bv.getAppArgs[0]!) == width'));
 assert(helper.includes('if h : n < 256 then return .byteLiteral'));
 assert(helper.includes('if h : n < 4294967296 then return .literal'));
 assert(!helper.includes('whnf'));assert(!helper.includes('reduce'));
 const checks=read('proof/AeneasScalarMatcherChecks.lean');
 for(const control of ['.U32 8 255','.U8 32 255','.U8 8 256','requireSubject .u8 .u32','requireSubject .u32 .u8','requireSubject (.record 0) .u8','(1,1,0,2)','(0,2,0,2)','(0,1,1,2)','(0,1,0,0)','error.isRuntime || error.isInterrupt','| .internal .. => throw error'])assert(checks.includes(control),control);
});
test('prepared Rust fixtures cover required contexts without changing existing cohorts',()=>{
 const fixture=read('tools/aeneas_byte_matches_fixture.rs');
 for(const name of ['boundary','grouped','local','returning','looping','unsupported_add','unsupported_usize'])assert(fixture.includes('pub fn '+name+'('),name);
 assert(fixture.includes('0 | 1 | 255'));assert(fixture.includes('while index < steps'));
 const previous=read('tools/aeneas_unsigned_checks.mjs');assert(previous.includes('707')||previous.includes('requests'));
 const receipt=JSON.parse(read('tools/fixtures/aeneas-u8-matcher-retained.json'));
 assert.equal(receipt.inputType,'Std.U8');assert.deepEqual(receipt.patterns,['10#uscalar','35#uscalar','32#uscalar','_']);
 assert(receipt.pending.includes('unrun'));assert.match(receipt.artifactSha256,/^[a-f0-9]{64}$/);
});
test('proof dependencies are explicit while arithmetic and completion contracts remain',()=>{
 const exporter=read('proof/ExportAeneasScalar.lean');
 assert(exporter.startsWith('import AeneasScalarTactics\n'));
 assert(exporter.includes('import AeneasScalarMatcher\n'));
 assert(exporter.includes('import AeneasScalarMatcher\\n'));
 assert.equal(exporter.split('throwError "checked arithmetic is currently limited to u32"').length-1,1);
 assert(exporter.includes('AeneasScalar.u8_cases'));
 assert(exporter.includes('scalar_return_finish'));assert(exporter.includes('#print axioms callee_eq'));
 const model=read('proof/AeneasScalarMatcher.lean');assert(model.includes('@UScalar.casesOn .U8 (fun _ => α) value f = f value.bv := by cases value; rfl'));
 assert(model.includes('#print axioms AeneasScalar.u8_cases'));
});

test('focused Lean driver requires actual completion ledgers and fresh outputs',()=>{
 const driver=read('tools/aeneas_matcher_checks.mjs');
 for(const needle of ["requireLeanSuccess(result,name,marker)","assert(existsSync(olean)","AENEAS FIXED MATCHER ADMISSION UNITS COMPLETE","'AeneasScalar.u8_cases'","rmSync(olean+suffix", "report.complete=true"])assert(driver.includes(needle),needle);
 const build=read('tools/build.sh');assert(build.includes('check node "$2/tools/aeneas_matcher_checks.mjs" "$1" "$2"'));assert(!build.includes('check lean -j1 -M4096 -DElab.async=false -DwarningAsError=true --root="$2/proof" -o "$1/AeneasScalarMatcherChecks.olean"'));
});

test('broader source cohort keeps exhaustive contexts and mandatory causal/refusal guards',async()=>{
 const {names,requests}=await import('./aeneas_byte_matches_checks.mjs');assert.deepEqual(names,['boundary','grouped','local','returning','looping']);assert.equal(requests.length,2054);
 for(const name of names.slice(0,4))for(let byte=0;byte<256;byte++)assert(requests.some(([n,args])=>n===name&&args[0]===byte));
 for(let byte=0;byte<256;byte++)for(const count of[0,1,2,7])assert(requests.some(([n,args])=>n==='looping'&&args[0]===byte&&args[1]===count));
 const harness=read('tools/aeneas_byte_matches.mjs');for(const guard of['requireClosedCompletion','requireKernelFalseClaim','requireAeneasExporterRejection','requireAbsent','runUnsignedRefusal','mutateProgramCertificate','withoutSourceProofs','--capture-only','report.captureOnly=true'])assert(harness.includes(guard),guard);
 assert(harness.indexOf('report.captureOnly=true')<harness.indexOf('report.complete=true'));assert(!harness.includes("kind:'u8-pattern-range'"));assert(harness.includes("assert(!text.includes('[\"byte_literal\",256]'))"));
});

test('closed matcher proofs expand metadata before simplification without auxiliary-name syntax',()=>{
 const exporter=read('proof/ExportAeneasScalar.lean');assert(exporter.includes('let unfold := if entry.matchers.isEmpty then')); assert(exporter.includes("let slot := state.instances.find? (·.key == entry.callee)"));
 assert(exporter.includes('else "  scalar_expand_matchers _root_." ++ (slot.map (·.functionName.toString)).getD entry.callee'));
 assert(!exporter.includes('entry.matchers.map (fun n => "_root_." ++ n.toString)'));
 assert(exporter.includes('else if liveUpdate && !scalarOffset entry then do'),
   'a scalar companion must not inherit a push capacity premise');
 assert(exporter.includes('let (domain, facts, room) ← if frontRemoval && !scalarOffset entry then do'),
   'only a removal receives the vector room premise');
 assert(exporter.includes('private def isResult : Scalar → Bool | .result .. => true | _ => false'));
 assert(!exporter.includes('resultInputs && !scalarOffset entry'),
   'a vector companion must not be case-split as a Result');
 assert(exporter.includes('let wordPayloadCases := if payloadPairs then "cases p0 <;> cases p1" else "cases p0"'));
 assert(exporter.includes(String.raw`let payloadParam := payloadReads || (payloadRecords && entry.parameters == [.record 0])
    let calleeFinish := if nestedRead then
        readCases ++ s!"exact (calls_lookup{index} _).trans (by rfl)\n"
      else if payloadParam then
        s!"{wordPayloadCases} <;> exact (calls_lookup{index} _).trans (by rfl)\n"`));
 assert(exporter.includes(String.raw`unfold ++ facts ++
        (if frontRemoval && !scalarOffset entry then
          -- The pure element and remainder theorem is independent of the live Rust ABI.
          let lemmas := String.intercalate "," (room ++ simps)
          match entry.tree with
          | .bind (.record 0) (.vectorRemoveFront .u32 0 (.param 0)) (.ret (.field 0 0 (.local 0))) =>
            -- Unfold the two evaluators' definitionally equal field matches.
            "  simpa [evalWith," ++ lemmas ++ "] using! AeneasFrontRemoval.ownedFront .u32 0 Value.uint p0\n"
          | _ =>
            let frontLaw := match entry.tree with
              | .vectorRemoveFront .u32 0 (.param 0) => "AeneasFrontRemoval.front .u32 0 Value.uint p0"
              | .vectorRemoveFront (.record 0) 1 (.param 0) => "AeneasFrontRemoval.front (.record 0) 1 encodeRecord0 p0"
              | _ => "AeneasFrontRemoval.pushFront p0 p1 0 (by simpa only [U32.max_eq] using room0)"
            "  simpa [" ++ lemmas ++ "] using " ++ frontLaw ++ "\n"
        else if taggedResults && entry.result == .u32 then
          -- The checked observer binds a Result before inspecting its error.
          -- Case splitting on the tag first would lose the successful record.
          let lemmas := String.intercalate "," simps
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr,AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok,pure_tc_eq,bind_tc_eq]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "  cases v with\n  | Ok _ => scalar_finish [" ++ lemmas ++ "]\n" ++
          "  | Err f => cases f <;> scalar_finish [" ++ lemmas ++ "]\n"
        else if scalarResults && scalarTryChain entries entry then
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr,pure_tc_eq,bind_tc_eq,AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok]\n" ++
          s!"  iterate {(callees entry.tree).length}\n" ++
          "    refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "    cases v using Aeneas.Std.core.result.Result.casesOn <;> simp only [" ++
          "Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch," ++
          "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual," ++
          "Aeneas.Std.bind_ok," ++
          "Aeneas.Std.bind_assoc,bind_tc_eq]\n" ++
          "    case Err => rfl\n"
        else if scalarResults && (scalarRecovery entries entry || nestedWordResult entries entry ||
            convertedWordResult entries entry) then
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr," ++
          (if convertedWordResult entries entry then "pure_tc_eq,bind_tc_eq,"
           else "equalValues,evalCondition,Bool.beq_eq_decide_eq,pure_tc_eq,bind_tc_eq,UScalar.eq_equiv_bv_eq,") ++
          "AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "  cases v <;> scalar_finish [" ++ String.intercalate "," (simps ++
            if nestedWordResult entries entry || convertedWordResult entries entry then
              ["Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch",
               "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual"]
            else []) ++ "]\n"
        else if payloadRecords && entries.length == 4 && i == 0 then
          let prepare := [program] ++ callRules.flatten ++
            ["evalCalls","evalArguments","evalExpr","pure_tc_eq","bind_tc_eq"] ++ codecNames ++
            ["decodePayload","Aeneas.Std.bind_assoc","Aeneas.Std.bind_ok"]
          let lemmas := String.intercalate "," (simps ++ ["decodePayload","Aeneas.Std.bind_assoc","Aeneas.Std.bind_ok"])
          "  simp [" ++ String.intercalate "," prepare ++ "]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun row => ?_)\n" ++
          "  cases h : _root_." ++ projection ++ " row <;> scalar_finish [h," ++ lemmas ++ "]\n"
        else if nestedRead then
          let rules := state.payloadBases.map fun id => s!"decodePayload{id}"
          "  " ++ readCases ++ "scalar_finish [" ++ String.intercalate "," (simps ++ rules) ++ "]\n"
        else if payloadParam then
          "  " ++ wordPayloadCases ++ " <;> scalar_finish [" ++ String.intercalate "," (simps ++ ["decodePayload"]) ++ "]\n"
        else if checkedWords then checkedProof entry simps
        else if (resultInputs && entry.parameters.any isResult) ||
            (recordOptions && entry.parameters.any isOptionalRecord) ||
            ((textPresence || liveIndex || optionResults) && entry.parameters.any isOption) then
          "  cases p0 <;> scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
        else if signedRem && hasOptionMatch entry.tree then
          "  cases hr : I32.checked_rem p0 p1 <;> scalar_finish [hr,evalTryRem," ++ String.intercalate "," simps ++ "]\n"
        else sourceProofTactic entry.tree program (room ++ simps) payloadCases ordered) ++`),
   'expand matchers first and keep scalar offsets and vector reads independent of Result proof tactics');
 assert(!exporter.includes('linter.auxLemma false'));
});

test('actual closed byte fixture pins the private extracted loop helper',()=>{
 const harness=read('tools/aeneas_byte_matches.mjs');
 for(const text of ["'ByteMatchSource.looping_loop'","assert.equal(document.functions.length,6)","publicFunctions:5,wholeLedgers:13,coherentLedgers:7","'Whole byte-match source/byte certificate',functionCount","'Coherent byte-match bytes',functionCount,'callee-only'"])assert(harness.includes(text),text);
 assert(harness.includes("exports:names.map((name,functionId)=>({name,function:functionId}))"));
});

test('byte decoder semantic forgery pins one typed resolver body and preserves siblings',async()=>{
 const {wrongByteArgumentDecoder:forge}=await import('./aeneas_byte_matches_checks.mjs');
 const row='  | "ByteMatchSource.boundary", [(Value.byte p0)] => do return Value.uint (← _root_.ByteMatchSource.boundary p0)';
 const other='  | "Other.f", [(Value.byte p0)] => do return Value.uint (← _root_.Other.f p0)';
 const suffix='\ntheorem callee_eq0 (p0 : U8) : True := by trivial\n';const original=row+'\n'+other+suffix;
 const changed=forge(original,'ByteMatchSource.boundary');assert.equal(changed,row.replace('boundary p0','boundary (0#u8)')+'\n'+other+suffix);
 for(const text of [other,original+'\n'+row,original.replace('Value.byte p0','Value.uint p0'),changed])assert.throws(()=>forge(text,'ByteMatchSource.boundary'));
 assert.throws(()=>forge(original,'Missing.f'));assert.throws(()=>forge(original,'bad"name'));
 const harness=read('tools/aeneas_byte_matches.mjs');assert(harness.includes('BYTE DECODER DEFINITIONS TYPECHECKED'));assert(harness.includes("assert(existsSync(definitionObject))"));assert(harness.indexOf("invoke('wrong-decoder-typechecked'")<harness.indexOf("invoke('wrong-decoder'"));
});

test('full gate requires actual byte-source suite and publishes only a completed fresh browser receipt',()=>{
 const build=read('tools/build.sh'),harness=read('tools/aeneas_byte_matches.mjs');
 assert(build.includes('check node "$2/tools/aeneas_byte_matches.mjs" "$1" "$2" "$3"'));
 assert(build.indexOf('check node "$2/tools/aeneas_unsigned.mjs"')<build.indexOf('check node "$2/tools/aeneas_byte_matches.mjs"'));
 assert(harness.includes("rmSync(join(outputRoot,'latest-report.json'),{force:true})"));
 assert(harness.indexOf('report.complete=true')<harness.indexOf("copyFileSync(join(out,'report.json'),join(outputRoot,'latest-report.json'))"));
 assert(harness.indexOf('report.captureOnly=true')<harness.indexOf('report.complete=true'));
 const html=read('browser/aeneas-byte-matches-test.html');for(const needle of ['report.complete&&!report.captureOnly','report.sourceFunctions,6','report.publicFunctions,5','report.cases,requests.length','native-results.json','checkBoundary(module,assert)','AENEAS BYTE MATCHES PASS'])assert(html.includes(needle),needle);
 assert(read('tools/verify.py').includes('("browser/aeneas-byte-matches-test.html", "AENEAS BYTE MATCHES PASS"'));
});
