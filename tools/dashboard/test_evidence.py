"""Optional extraction replay against the original, digest-pinned Actions ZIPs."""
from copy import deepcopy
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from extract import cert, extract, verification
from schema import canonical, check
from render import dashboard, history, inputs, load_snapshot

def denied(label,expected,operation,report):
    try:
        operation()
    except ValueError as e:
        check(str(e)==expected, f'{label} failed for an unexpected reason')
        report.append(label)
        return
    raise ValueError('Accepted unexpected evidence for '+label)

def run(args):
    emitted = history()[-1] / "evidence.json"
    pins = load_snapshot(emitted)["source"]
    sample = extract(pins, args.archives, args.compiler)
    check(canonical(sample) == emitted.read_bytes(), "Snapshot changed")
    blocked=[]
    def wrong_digest(p):
        certs = p["artifacts"]["certificates"]
        for entry in p["artifacts"].values():
            if entry["id"] == certs["id"]:
                entry["sha256"] = "0" * 64

    mismatches=[
      ('Wrong archive digest',wrong_digest,'Archive identity'),
      ('Wrong source blob',lambda p:p['inputs'].update({'SYNTAX-ROADMAP.md':'0'*40}),'Unexpected Git blob SYNTAX-ROADMAP.md'),
      ('Wrong archive revision',lambda p:p['artifacts']['verification'].update(head='0'*40),'Artifact scope'),
      ('Unsuccessful certificate job',lambda p:next(j for j in p['runs'][str(p['proofRun'])]['jobs'] if j['name']=='Pinned Linux certificates').update(result='failure'),'Incomplete required job'),
      ('Different workflow',lambda p:p['runs'][str(p['proofRun'])].update(event='pull_request'),'Unexpected workflow'),
      ('Mixed run attempt',lambda p:p['runs'][str(p['proofRun'])].update(attempt=1000),'Job identity')]
    for label,change,reason in mismatches:
        copy=deepcopy(pins)
        change(copy)
        denied(label,reason,lambda:extract(copy,args.archives,args.compiler),blocked)
    with ZipFile(args.archives/(str(pins['artifacts']['verification']['id'])+'.zip')) as archive:
        rev=sample['comparison']['compiler']
        replay=sample['comparison']['replay_file']
        class Edited:
            def __init__(self,file,mutate):
                self.file,self.mutate=file,mutate
            def namelist(self):
                return archive.namelist()
            def read(self,name):
                raw=archive.read(name)
                if name!=self.file:return raw
                value=json.loads(raw)
                self.mutate(value)
                return json.dumps(value).encode()
        changed=Edited(replay,lambda value:value['routes']['llbc']['parity'].update(histories=0))
        denied('Mismatched parity inputs','Scanner inputs or replay scopes differ',lambda:verification(changed,rev),blocked)
        changed=Edited('vetch/vetch/target/bench/report.json',lambda x:x['variants']['shared']['timings'].update(scanner_headings=0))
        denied('Mismatched benchmark inputs','Benchmark workloads disagree',lambda:verification(changed,rev),blocked)
        missing=Edited('_temp/validation-timings.json',lambda value:value.update(records=[]))
        no_timings=deepcopy(sample)
        no_timings['comparison']=verification(missing,rev)
        check(dashboard(no_timings,False).count('Unavailable')>=2,'Missing timing rendered as a number')
    with ZipFile(args.archives / (str(pins["artifacts"]["certificates"]["id"]) + ".zip")) as archive:
        class Incomplete:
            def read(self, name):
                raw = archive.read(name)
                if name == "certificate-shard.log":
                    raw = raw.replace(b"passed Aeneas fixture", b"omitted Aeneas fixture", 1)
                return raw
        denied("Missing fixture stage", "Missing or repeated fixture stage", lambda: cert(Incomplete()), blocked)
    return dict(identical_snapshot=True, missing_timing_unavailable=True, rejected_inputs=blocked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        args.compiler = Path(folder)
        data = load_snapshot(history()[-1] / "evidence.json")
        inputs(data["source"]["inputs"], args.compiler)
        print(json.dumps(run(args), indent=2))
