"""Extract a public snapshot offline using read-only CI downloads. No raw logs in the output."""
import json, math, re, zipfile

from schema import check, exact, job, one, sha, validate, validate_source

def read_archive(pin, role, directory):
    info = pin['artifacts'][role]
    run = pin['runs'][str(info['run'])]
    verification = role == 'verification'
    name = 'Pinned Linux verification' if verification else 'Pinned Linux certificates'
    j = job(run,name)
    check(j['result']=='success' and j['status']=='completed', name+' incomplete')
    check(info['name']==('compiler-verification-log' if verification else 'certificate-shard-log'), 'Artifact scope')
    check(info['head']==run['sha'] and run['id']==info['run'], 'Artifact head')
    check(j['start']<=info['created']<=j['end']<=pin['as_of'],'Artifact clock/attempt')
    path=directory/(str(info['id'])+'.zip')
    check(path.stat().st_size==info['size'] and sha(path.read_bytes())==info['sha256'], 'Archive identity')
    return zipfile.ZipFile(path)

def cert(z):
    summary=json.loads(z.read('aeneas-fixture-coverage.json'))
    manifest=z.read('aeneas-fixture-manifest.json')
    rows=json.loads(manifest)
    log=z.read('certificate-shard.log').decode()
    check("Diagnostic preflight only" not in log, "Expected the full certificate run")
    passed = re.findall(r"^\[validation\] passed Aeneas fixture (\w+): ", log, re.M)
    check(sorted(passed) == sorted(row["fixture"] for row in rows), "Missing or repeated fixture stage")
    check(len(summary["registry_exports"]) == len(set(summary["registry_exports"])), "Duplicate registry export")
    n_exports,n_edits=map(int,one(re.findall(r'^aeneas units: (\d+) exports certified, (\d+) mutations refused\.$',log,re.M),'certificate summary'))
    exports=set()
    edits=set()
    for fixture in rows:
        label=fixture['fixture']
        for name in fixture['exports']:
            check((label,name) not in exports, 'Duplicate export')
            exports.add((label,name))
        for name,kind in fixture['mutations']:
            check(name in fixture['exports'] and (label,name,kind) not in edits,'Invalid control')
            edits.add((label,name,kind))
    check(n_exports==len(exports)==summary['exports'] and n_edits==len(edits)==summary['mutations'],'Certificate totals')
    check(len({row['fixture'] for row in rows})==len(rows)==summary['fixtures'],'Fixture totals')
    check(not summary['omitted_exports'] and not summary['exports_without_mutations'] and exports=={(f,n) for f,n,_ in edits},'Incomplete controls')
    local=summary['local']
    check(local['unique']==local['shared_llbc']+local['shared_aeneas']-local['overlap'],'Deduplication')
    check(n_exports==local['shared_llbc']+local['shared_aeneas']+len(summary['registry_exports']),'Registry count')
    check(set(summary['registry_exports'])<={f+'.'+n for f,n in exports}, 'Unknown registry export')
    check(round(100*local['unique']/local['feature_functions'],1)==local['percent'],'Bad percentage')
    scan=one(re.findall(r'^scanner: (\d+) mutations rejected \((\d+) by the parser, (\d+) by the kernel-checked symbolic executor, (\d+) by the exact-bytes theorem\)\.$',log,re.M),'scanner checks')
    scan=list(map(int,scan))
    check(sum(scan[1:])==scan[0],'Scanner controls')
    return dict(summary,manifest_sha256=sha(manifest),scanner_controls=dict(zip(['total','parser','executor','bytes'],scan)))

def verification(z, rev):
    root='vetch/vetch/target/'
    benchmark=json.loads(z.read(root+'bench/report.json'))
    for variant in ('default','shared'):
        sizes=benchmark['variants'][variant]['sizes']
        for module in ('todo-app.mjs','scanner.mjs','counter.mjs'):
            check(all(isinstance(sizes[module][k],int) and sizes[module][k]>0 for k in ('raw','gzip','min','min_gzip')),'Module sizes')
        for key in ('add_100','toggle_each_100','scanner_mib_per_s'):
            value=benchmark['variants'][variant]['timings'][key]
            check(math.isfinite(value) and value>0,'Missing or invalid benchmark timing')
    check(benchmark['rounds']>0 and benchmark['n']==100, 'Benchmark configuration changed')
    headings=[benchmark['variants'][v]['timings']['scanner_headings'] for v in ('shared','default')]
    check(headings[0]==headings[1] and headings[0]>0,'Benchmark workloads disagree')
    timing=json.loads(z.read('_temp/validation-timings.json'))
    check(timing['schema']==1,'Timing schema')
    log=z.read('_temp/compiler-verification.log').decode()
    check('Benchmark rows: default (historical reference), shared (installed).' in log,'Unknown benchmark mapping')
    times={}
    for target in ('host','wasm'):
        pattern=r'/target/emitter/debug/llbc-emit-js \S+/byte-predicates/'+target+r'\.llbc \S+/byte-predicates/'+target+r'\.mjs \S+/bindings\.json$'
        found=[r for r in timing['records'] if re.search(pattern,r['name'])]
        # Never extrapolate missing measurements or merge several invocations.
        times[target]=found[0]['seconds'] if len(found)==1 and found[0]['status']=='passed' else None
    counter=re.findall(r'^Core/Oxc counter parity passed native, (\d+) seeded export observations, signed-zero and admission checks\.$',log,re.M)
    check(len(set(counter))==1, 'Counter suite changed or missing')
    replay_name=one((f for f in z.namelist() if f.endswith('/compact/replay/report.json')),'scanner replay')
    replay=json.loads(z.read(replay_name))
    check(replay['complete'] and replay['compilerRevision']==replay['proofRevision']==rev,'Mixed replay revisions')
    checks={}
    scopes=[]
    for route in ('llbc','aeneas'):
        rec=replay['routes'][route]
        parity=rec['parity']
        check(parity['complete'] and parity['frontend']==route,'Incomplete replay')
        module='scanner-'+route+'.mjs'
        file=replay['artifacts'][module]
        check(file['bytes']==rec['bytes'] and any(k.endswith('/'+module) and v==file['sha256'] for k,v in parity['bindings'].items()),'Mismatched JS witness')
        check(parity['publishedFiles']['scanner.mjs']==file['sha256'],'Unmatched published scanner bytes')
        inputs={name:one((h for path,h in parity['bindings'].items() if path.endswith('/'+name)),name)
                for name in ('native','node','scanner_unit_cases.mjs','scanner_unit.mjs')}
        scopes.append((inputs,parity['histories'],parity['coreTransitions']))
        receipt=replay_name.removesuffix('report.json')+'browser-'+route+'/result.json'
        browser=json.loads(z.read(receipt))
        state=browser['state']
        check(browser['valid'] and state['sawPending'] and not state['errors'] and
              state['text']==browser['expected']=='SCANNER UNIT '+route.upper()+' PASS' and
              state['nonce']==browser['nonce'] and state['href']==browser['url'],'Browser result mismatch')
        controls=rec['mutations']
        check(len(set(controls))==len(controls),'Duplicate scanner mutation')
        matches=one(re.findall('Chromium passed the original '+route+r' TodoMVC browser replay and all (\d+) ABI comparisons',log),'TodoMVC replay')
        checks[route]=dict(histories=parity['histories'],transitions=parity['coreTransitions'],mutations=len(controls),
                          module=file,todo_abi=int(matches),browser=state['text'])
    check(scopes[0]==scopes[1], 'Scanner inputs or replay scopes differ')
    return dict(scanner_inputs_sha256=scopes[0][0],benchmark=benchmark,emitter_seconds=times,scanner=checks,counter_seeded_per_replay=int(counter[0]),
                compiler=rev,configuration=dict(lean=replay['lean'],node=replay['node'],rust=replay['rustc'].splitlines()[0]),
                replay_file=replay_name,benchmark_sha256=sha(z.read(root+'bench/report.json')))

def registration(pin, current, git_dir):
    ledger=json.loads(exact(git_dir,pin['inputs'],'tools/proof_coverage.json'))
    roadmap=exact(git_dir,pin['inputs'],'SYNTAX-ROADMAP.md').decode().split('<!-- begin proof inventory -->')[1].split('<!-- end proof inventory -->')[0]
    registered,total,pct=one(re.findall(r'registers \*\*(\d+) of (\d+)\*\* public fixture functions \(([\d.]+)%\)',roadmap),'ledger')
    loc=current['local']
    check((int(registered),int(total),float(pct))==(loc['unique'],loc['feature_functions'],loc['percent']),'Ledger mismatch')
    check(float(pct)==ledger['certified_percent'],'Registration rate')
    gaps={k:len(v) for k,v in ledger['unproved'].items()}
    check(all(len(v)==len(set(v)) for v in ledger['unproved'].values()),'Duplicate gaps')
    check(sum(gaps.values())==int(total)-int(registered),'Gap count')
    return dict(registered=int(registered),total=int(total),percent=float(pct),unregistered_by_file=gaps)


def extract(pin, archive_dir, git_dir):
    validate_source(pin)
    full = pin["runs"][str(pin["comparisonRun"])]
    with read_archive(pin,'certificates',archive_dir) as z:
        current=cert(z)
    if pin["comparisonRun"] == pin["proofRun"]:
        prior = current
    else:
        with read_archive(pin, "previous", archive_dir) as z:
            prior = cert(z)
    with read_archive(pin,'verification',archive_dir) as z:
        compare=verification(z,full['sha'])
    registered = registration(pin, current, git_dir)
    result = dict(source=pin,registration=registered,
                coverage=current,comparison=compare,previous_certificate=prior,
                identical_manifest=prior['manifest_sha256']==current['manifest_sha256'])

    validate(result)
    return result
