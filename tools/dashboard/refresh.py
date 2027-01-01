"""Refresh source identities from saved public GitHub metadata. No network or build commands."""
import argparse, json, re
from datetime import datetime
from pathlib import Path
from schema import check, digest, one, validate_source

def read(root,name):
    return json.loads((root/(str(name)+'.json')).read_bytes())

def collect(root,i):
    run=read(root,i)
    check(run['id']==i and run['repository']['full_name']=='jonathanKingston/vetch'
          and not run['repository']['private'],'Repository or run mismatch')
    check((run['head_branch'],run['event'],run['path'])==('main','push','.github/workflows/verify.yml'),
          'Expected a main verification run')
    jobs=read(root,f'{i}-jobs')
    check(jobs['total_count']==len(jobs['jobs']),'Missing job page')
    selected=[]
    for j in jobs['jobs']:
        if j['name'] not in ('Quick checks','Pinned Linux certificates','Pinned Linux verification','Vetch merge gate'):
            continue
        check(j['head_sha']==run['head_sha'] and j['run_id']==i and j['run_attempt']==run['run_attempt'],'Mixed jobs')
        selected.append(dict(id=j['id'],name=j['name'],run=i,head=j['head_sha'],status=j['status'],result=j['conclusion'],
                             runner=one(j['labels'],'runner'),start=j['started_at'],end=j['completed_at'],attempt=j['run_attempt']))
    return dict(id=i,sha=run['head_sha'],attempt=run['run_attempt'],event=run['event'],branch=run['head_branch'],
                workflow=run['path'],status=run['status'],result=run['conclusion'],start=run['run_started_at'],jobs=selected)

def artifact(root,run,name):
    listing=read(root,str(run['id'])+'-artifacts')
    check(listing['total_count']==len(listing['artifacts']),'Missing artifact page')
    a=one((a for a in listing['artifacts'] if a['name']==name),name)
    origin=a['workflow_run']
    check(origin['repository_id'] == origin['head_repository_id'] == 1485937727, 'Artifact repository')
    check((origin['id'],origin['head_sha'],origin['head_branch'])==(run['id'],run['sha'],'main'),'Mixed archives')
    check(re.fullmatch('sha256:[0-9a-f]{64}',a['digest']),'Missing archive hash')
    return dict(id=a['id'],run=origin['id'],head=origin['head_sha'],sha256=a['digest'][7:],size=a['size_in_bytes'],
                created=a['created_at'],name=name,expires=a['expires_at'])

def tree(root,ref,files):
    data=read(root,ref+'-tree')
    check(not data['truncated'],'Truncated Git tree')
    if data['sha']!=ref:
        commit=read(root,ref+'-commit')
        check(commit['sha']==ref and commit['commit']['tree']['sha']==data['sha'],'Incorrect Git tree')
    blobs={f['path']:f['sha'] for f in data['tree'] if f['type']=='blob'}
    return {path:blobs[path] for path in files}

def refresh(args):
    pin=json.loads(args.previous.read_bytes())["source"]
    validate_source(pin)
    root=args.metadata
    datetime.strptime(args.as_of,'%Y-%m-%dT%H:%M:%SZ')
    check(pin['as_of']<=args.as_of,'Snapshot clock moved backwards')
    proof=collect(root,args.proof)
    full=collect(root,args.completed)
    check(full['start']<=proof['start'],'Comparison run cannot postdate the proof run')
    runs={str(r['id']):r for r in (proof,full)}
    # Import only the public merge details used in the narrative.
    for number in args.landed:
        pull = read(root, f"{number}-pr")
        base = pull["base"]
        check(pull["number"] == number and pull["merged"] is True and base["ref"] == "main"
              and base["repo"]["full_name"] == "jonathanKingston/vetch"
              and base["repo"]["private"] is False, "Expected a merged Vetch PR")
        check(str(number) not in pin["commits"], "Existing change already recorded")
        pin["commits"][str(number)] = dict(sha=pull["merge_commit_sha"], title=pull["title"],
                                            landed=pull["merged_at"])
    # Preserve only older run identities cited by the dated entries.
    articles = json.loads(Path(__file__).with_name("changelog.json").read_bytes())["landed"]
    cited = {pin["commits"][str(a["pr"])]["sha"] for a in articles
             if a["evidence"] in ("jobs", "completed")}
    for r in pin['runs'].values():
        if r['sha'] in cited and all(r['sha']!=v['sha'] for v in runs.values()):
            runs[str(r['id'])]=r
    for r in runs.values():
        check(r['start']<=args.as_of and all((j['end'] or j['start'] or r['start'])<=args.as_of for j in r['jobs']),
              'Snapshot precedes a job')
    artifacts=dict(certificates=artifact(root,proof,'certificate-shard-log'),
                   verification=artifact(root,full,'compiler-verification-log'),
                   previous=artifact(root,full,'certificate-shard-log'))
    pages=args.pages or pin['pages']
    digest(pages, 40)
    digest(proof['sha'], 40)
    pin.update(as_of=args.as_of,compiler=proof['sha'],proofRun=proof['id'],comparisonRun=full['id'],runs=runs,
               artifacts=artifacts,inputs=tree(root,proof['sha'],pin['inputs']),pages=pages,
               assets=tree(root,pages,pin['assets']))
    validate_source(pin)
    return pin

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('metadata',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--previous', type=Path,
                   default=max(Path(__file__).with_name('snapshots').glob('*/evidence.json')))
    p.add_argument('--landed', type=int, action='append', default=[], help='A new merged PR number')
    p.add_argument('--proof',type=int,required=True)
    p.add_argument('--completed',type=int,required=True)
    p.add_argument('--as-of',required=True)
    p.add_argument('--pages',help='Reviewed Pages commit')
    args=p.parse_args()
    result = refresh(args)
    with args.output.open("x", encoding="utf-8") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
