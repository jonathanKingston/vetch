"""Build /dashboard/ and /changelog/ plus one standalone, script-free reading copy."""
import argparse,base64,datetime as dt,hashlib,json,re,os,shutil,subprocess
from tempfile import TemporaryDirectory
from urllib.parse import urljoin, urlparse
from pathlib import Path
from html import escape
from schema import (FULL, PROOF, blob, canonical, check, digest, exact, fields, job, one, sha, successor, validate, validate_source)
from extract import extract, registration

REPO='https://github.com/jonathanKingston/vetch'
LIVE='https://vetch.dev'
def a(url,title):
    return f'<a href="{escape(str(url),quote=True)}">{escape(str(title))}</a>'
def date(stamp,clock=True):
    d=dt.datetime.fromisoformat(stamp.replace('Z','+00:00')).astimezone(dt.timezone.utc)
    return str(d.day)+' '+'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split()[d.month-1]+' '+str(d.year)+(d.strftime(' · %H:%M UTC') if clock else '')
def time(stamp,clock=True):
    return f'<time datetime="{escape(stamp)}">{date(stamp,clock)}</time>'
def gh(path,label,ref):
    return a(f'{REPO}/blob/{ref}/{path}',label)
def commit(sha,label):
    return a(f'{REPO}/commit/{sha}',label)
def joblink(r,name,label):
    return a(f'{REPO}/actions/runs/{r["id"]}/job/{job(r,name)["id"]}',label)
def runlink(r,label):
    return a(f'{REPO}/actions/runs/{r["id"]}',label)
def status(r):
    return {'success':'passed','failure':'failed','skipped':'skipped','cancelled':'cancelled','timed_out':'timed out',
           'in_progress':'in progress','queued':'queued','waiting':'waiting'}.get(r.get('result') or r['status'],'unreported')
def fmt(s):
    return 'Unavailable' if s is None else f'{s:.3f} s'
def n(v):
    return f'{v:,}'
def rail(part,total,css=''):
    return f'<div class="rail {css}" aria-hidden="true"><i style="width:{part/total:.5%}"></i><i style="width:{1-part/total:.5%}"></i></div>'
def table(cap,head,rows,cls=''):
    h=''.join(f'<th role="columnheader" scope="col">{col}</th>' for col in head)
    b=''.join('<tr role="row"><th scope="row" role="rowheader">'+row[0]+'</th>'+''.join(f'<td role="cell">{v}</td>' for v in row[1:])+'</tr>' for row in rows)
    return f'<table class="{cls}" role="table"><caption>{cap}</caption><thead role="rowgroup"><tr role="row">{h}</tr></thead><tbody role="rowgroup">{b}</tbody></table>'

def dashboard(d,offline):
    src=d['source']
    current=src['runs'][str(src['proofRun'])]
    prior=src['runs'][str(src['comparisonRun'])]
    r=d['registration']
    c=d['coverage']
    local=c['local']
    ll,ae,over=local['shared_llbc'],local['shared_aeneas'],local['overlap']
    reg,total=r['registered'],r['total']
    gap=total-reg
    library=len(c['registry_exports'])
    scan=c['scanner_controls']
    p=d['comparison']
    details=p['benchmark']
    left,right=p['scanner']['llbc'],p['scanner']['aeneas']
    fullsha=prior['sha']
    mr=src['compiler']
    full=job(prior,'Pinned Linux verification')
    recent=job(current,'Pinned Linux verification')
    def guide(p,label):return gh(p,label,mr)
    proof=joblink(current,'Pinned Linux certificates','Certificate job')
    report=joblink(prior,'Pinned Linux verification','Verification job')
    refurl=LIVE if offline else '..'
    gaprows=sorted(r['unregistered_by_file'].items(),key=lambda kv:(-kv[1],kv[0]))
    gaplist=''.join('<li>'+guide(file,file.split('/')[-1])+f'<b aria-hidden="true" style="width:{count/gaprows[0][1]:.4%}"></b><strong>{count}</strong></li>' for file,count in gaprows[:5])
    other=sum(x[1] for x in gaprows[5:])
    sources=''.join('<li>'+guide(file,file.split('/')[-1])+f' · {count}</li>' for file,count in gaprows[5:])
    expand=f'<details><summary>{other} more across {len(gaprows)-5} files</summary><ul class="sources">{sources}</ul></details>' if len(gaprows)>5 else ''
    archives = [(src["artifacts"]["certificates"], "Certificate archive"),
                (src["artifacts"]["verification"], "Verification archive")]
    if current["id"] != prior["id"]:
        archives.append((src["artifacts"]["previous"], "Earlier certificate archive"))
    results=''.join('<li>'+a(f'{REPO}/actions/runs/{entry["run"]}/artifacts/{entry["id"]}',label)+
        f' · {time(entry["created"])}<br><span class="digest">SHA-256 {entry["sha256"]}</span></li>' for entry,label in archives)
    source_link= a('./evidence.json','Download the evidence JSON') if not offline else 'The accompanying source package includes the evidence JSON.'
    if current['id']==prior['id']:
        context='The same workflow produced the certificates and measurements below.'
    elif recent['result']=='success':
        context='Comparison tables retain the earlier pinned run.'
    else:
        context='Timings and parity for this revision are unavailable in this snapshot. See the earlier completed run below.'
    old=d['previous_certificate']
    if current['id']==prior['id']: continuity=''
    elif d['identical_manifest']:
        continuity=f'<p class="meta">The fixture manifests on {commit(mr,mr[:8])} and {commit(fullsha,fullsha[:8])} are identical. Both jobs checked {n(c["exports"])} exports and refused {n(c["mutations"])} mutations.</p>'
        check((c['exports'],c['mutations'])==(old['exports'],old['mutations']),'Unsafe comparison')
    else: continuity='<p class="meta">The fixture lists changed. No direct comparison is shown.</p>'
    if offline:
        sample=f'''<div class="frame"><h3>Try the heading scanner</h3>
<p>Set the chunk size to one byte. The scanner should count a line starting with <code># </code> even when the hash and space arrive separately.</p>
<p>{a(LIVE+'/scanner/','Open the working demo on vetch.dev')}</p>
<p class="meta">The demo runs a separate, minified build. Its bytes differ from the checked module.</p></div>'''
    else:
        sample='''<div class="frame" id="try-scan"><h3>Try the heading scanner</h3>
<p>Scan one byte at a time. Change <code>##</code> to <code>#</code> and scan again to count one more heading.</p>
<form class="sample">
<label for="source">Markdown fragment</label>
<textarea id="source" spellcheck="false" rows="3"># Orchard
## Apples
# Harvest</textarea>
<div class="controls"><label for="chunk">Bytes per chunk</label><input id="chunk" type="number" min="1" max="65536" value="1" required><button type="submit">Scan</button></div>
<output id="result" for="source chunk scanner-mode" aria-live="polite"></output>
<details><summary>Compare execution modes</summary>
<label for="scanner-mode">Engine</label><select id="scanner-mode"><option value="js">Emitted JavaScript</option><option value="wasm">Direct Rust to Wasm</option><option value="js-vm">Bytecode in JavaScript</option><option value="wasm-vm">Bytecode in WebAssembly</option></select>
<p id="scanner-mode-detail" class="meta"></p></details></form>
<p class="nojs">This example needs JavaScript. The sample contains two top-level markers.</p>
<p class="meta">The <a href="../scanner/">Pages demo</a> runs a separate, minified build. Its bytes differ from the checked module.</p></div>'''
    guide_rows=[
        ('Numbers','Checked arithmetic on <code>u32</code> and <code>i32</code>. A <code>u64</code> crosses the boundary as <code>bigint</code>.','The scalar path rejects a public <code>i64</code> input and '+guide('tools/unsupported.rs','u32::rotate_left')+'.'),
        ('Control flow','Loops, records, concrete generic calls and selected <code>Option</code> and <code>Result</code> matches. '+guide('tools/fixtures/differential/mixed_records.rs','Mixed example')+'.','Public entry points need concrete types. Stored closures and <code>dyn Trait</code> fall outside this subset.'),
        ('Text and arrays','String operations and '+guide('tools/collections.rs','collection examples')+'. Borrowed bytes use <code>Uint8Array</code>.','A <code>Vec&lt;u8&gt;</code> uses an ordinary array. Check the receiver and operation before choosing a binding.'),
        ('Async','Experimental, opt-in. '+guide('examples/async-proof-spike/README.md','Selected tasks')+' lower to synchronous Rust.','The ordinary path rejects native coroutines. Lean checks start after lowering and exclude browser scheduling.')]
    samples=table('Examples from the support guide',['Rust','Tested combinations','Limits and boundary'],guide_rows,'rust')
    def both(key):
        return [details['variants'][v][key] for v in ['shared','default']]
    def size_table(key,caption):
        return table(caption,['Module','Shared','Legacy'],[(name,*[n(t[module][key]) for t in both('sizes')]) for name,module in [('Counter','counter.mjs'),('Scanner','scanner.mjs'),('TodoMVC','todo-app.mjs')]])
    speed=table('Runtime medians',['Workload','Shared','Legacy'],[(name,*[f'{v[key]:.1f}' for v in both('timings')]) for name,key in [('Add 100 tasks (ms)','add_100'),('Toggle 100 tasks (ms)','toggle_each_100'),('Scan (MiB/s)','scanner_mib_per_s')]])
    parity=table('Compact scanner replay',['Measure','LLBC','Aeneas'],[(label,n(left[k]),n(right[k])) for label,k in [('Input histories','histories'),('Core transitions','transitions'),('Mutations rejected','mutations')]])
    times=p['emitter_seconds']
    article_link='#changelog' if offline else '../changelog/'
    return f'''<header><div class="byline"><span>Snapshot · {time(src["as_of"])}</span>{a(article_link,"Engineering changelog")}</div>
<h1>Compiler progress</h1>
<p class="lede">What Vetch compiles from Rust, what Lean checked in the emitted JavaScript and how the result compares with native Rust.</p>
<nav class="guide" aria-label="Dashboard"><a href="#proofs">Proofs</a><a href="#support">Rust support</a><a href="#parity">Parity</a><a href="#measurements">Size and timing</a><a href="#evidence">Sources</a></nav></header>
<section class="band" id="proofs" aria-labelledby="proof-title">
<h2 id="proof-title">Fixture coverage</h2>
<div class="twos">
<div>
<p class="kicker">Local functions registered</p>
<p class="mainstat">{reg} <span>of {total}</span></p>
{rail(reg,total)}
<p class="key"><strong>{r['percent']:.1f}% registered</strong><span>{gap} unregistered</span></p>
<p>Each function in the local test corpus counts once. Registration assigns a check to run. This percentage describes those fixtures alone.</p>
<details><summary>How the inventory counts functions</summary><p>{ll} registrations use LLBC, the compiler’s typed input. {ae} use Aeneas, which models Rust in Lean. The groups share {over} functions.</p><p>{guide('SYNTAX-ROADMAP.md#proof-backlog','Fixture inventory')} · {guide('tools/proof_coverage.json','Missing registrations')}</p></details>
</div>
<div>
<p class="kicker">Export checks certified by Lean</p>
<p class="mainstat plum">{n(c['exports'])} <span>across {c['fixtures']} fixtures</span></p>
{rail(ll+ae,c['exports'],'purple')}
<p class="key"><strong>{ll+ae} local checks</strong><span>{library} registry checks</span></p>
<p>Lean checked {reg} distinct local functions, counting both routes for the {over} shared functions. The job also checked {library} exports from registry crates.</p>
<details><summary>{n(c['mutations'])} mutations rejected</summary><p>The checker rejected every deliberate change in this fixture batch. {len(c['omitted_exports'])} exports were missing and {len(c['exports_without_mutations'])} lacked a mutation control.</p><p>{proof} · {guide('tools/certificate_report.py','Manifest checks')}</p></details>
</div></div>
<div class="runs"><p><strong>{commit(mr,"Compiler source")}</strong> · {proof} {status(job(current,"Pinned Linux certificates"))} · {joblink(current,"Pinned Linux verification","Full verification")} {status(recent)}</p>
<p class="meta">{context}</p></div>
</section>
<section class="band" aria-labelledby="gaps">
<div class="twos"><div><h2 id="gaps">Open checks</h2>
<p>Files with the most unregistered functions. A missing check leaves a proof gap even when the code compiles.</p>
<ul class="minibars">{gaplist}</ul>
{expand}</div>
<div><h2>What a certificate covers</h2>
<p>Lean checks a named export in the exact emitted JavaScript against its Aeneas model. An ordinary compile runs no Lean check. Minification changes the bytes.</p>
<p>For your crate, use <code>--certify</code> and read each result in <code>report.json</code>. Use <code>--certify=require</code> to fail the build on any unverified export.</p>
<p>{guide("docs/proofs.md","Proof scope and assumptions")}</p>
<details><summary>Scanner controls, counted separately</summary><p>The scanner suite rejected {scan['total']} edits. The parser caught {scan['parser']}, symbolic execution caught {scan['executor']} and the exact-bytes check caught {scan['bytes']}. These belong to a separate suite.</p>{guide("tools/test_counter_validation.py","Mutation tests")}</details></div></div>
</section>
<section id="support" class="band" aria-labelledby="types"><h2 id="types">Rust support</h2>
<p>Shared Core and Oxc are the default compiler path. An unsupported translation stops the build. Concrete types, the target and calls reachable from the export all matter.</p>
{samples}<p>{guide("docs/rust-support.md","Full Rust support guide")} · {guide("docs/quickstart.md","Compile a crate")}</p></section>
<section id="parity" class="band" aria-labelledby="parity-title">
<p class="kicker">Completed run · {time(full['end'])} · {commit(fullsha,"Source")}</p>
<h2 id="parity-title">Agreement with native Rust</h2>
<div class="twos"><div>
<p>Both scanner paths passed the browser checks. They replayed the same input histories, so adding the columns would count the histories twice.</p>
{parity}
<p>The counter matched native Rust for {n(p['counter_seeded_per_replay'])} seeded observations per replay. TodoMVC also passed {left['todo_abi']} interface comparisons on LLBC and {right['todo_abi']} on Aeneas against the reference emitter.</p>
<p class="meta">{report} · {gh("tools/verify_compact_scanner.py","Replay checks",fullsha)}</p></div>
{sample}</div></section>
<section id="measurements" class="band" aria-labelledby="timing-title">
<p class="kicker">{runlink(prior,"Completed run")} · {time(full['end'])}</p>
<h2 id="timing-title">Size and timing</h2>
<p>The installed shared compiler and the legacy reference ran on the same machine. The report calls the reference “default” for historical reasons.</p>
<div class="twos group">
<div><h3>JavaScript output</h3>{size_table("min_gzip","Minified and gzipped bytes")}
<p class="meta">Bundled ES modules, esbuild target ES2024 and gzip level 9. {a(refurl+"/sizes/#build-types","Published demo sizes")} use a different build and compression method.</p>
<details><summary>Other byte counts</summary>{size_table("raw","Bundle before minification")}{size_table("min","Minified bundle")}{size_table("gzip","Unminified bundle, gzip level 9")}</details></div>
<div><h3>Browser performance</h3>{speed}
<p class="meta">{escape(details['chrome'])}, {details['rounds']} alternating rounds in fresh tabs. Lower milliseconds and higher MiB/s are better. These timings describe this run.</p>
<p class="meta">{gh("tools/bench/run.mjs","Benchmark method",fullsha)}</p></div></div>
<div class="group"><h3>Compiler time</h3>
<p><code>llbc-emit-js</code> · debug build · byte-predicates fixture · {escape(full['runner'])}</p><p><code>host.llbc</code> &nbsp; <strong>{fmt(times['host'])}</strong> &nbsp; · &nbsp; <code>wasm.llbc</code> &nbsp; <strong>{fmt(times['wasm'])}</strong></p><p>Each available measurement covers one emission command. Rust extraction and proof checking are separate.</p>
<p class="meta">Repeated emitter samples for this fixture are unavailable.</p></div></section>
<section class="band" id="evidence" aria-labelledby="ev-title"><h2 id="ev-title">Sources and scope</h2>
<p>{runlink(current,'Latest recorded run')} · {runlink(prior,'Completed comparison run')} · {source_link}</p>
{continuity}
<details><summary>Build configuration and artifact identities</summary>
<p>Both jobs ran on Ubuntu 24.04. The completed replay reports {escape(p['configuration']['rust'])}, Node {escape(p['configuration']['node'])} and {escape(p['configuration']['lean'])}.</p>
<p>{guide(".github/workflows/verify.yml","Verification workflow")} · {guide("docs/ci.md","Reproduction guide")} · {commit(src['pages'],"Pages source")}</p>
<ul class="sources">{results}</ul><p class="meta">GitHub archive downloads may require sign-in and expire. This snapshot keeps the extracted counts and file identities.</p>
<p>Checked scanner modules in the completed replay</p>
<ul class="sources">{''.join('<li>'+key.upper()+' · '+n(v['module']['bytes'])+' bytes<br><span class="digest">SHA-256 '+v['module']['sha256']+'</span></li>' for key,v in sorted(p['scanner'].items()))}</ul></details></section>'''

def notes(d, offline):
    s = d["source"]
    stories = json.loads(Path(__file__).with_name("changelog.json").read_bytes())
    fields(stories, "landed experimental")

    def landed(number):
        return commit(s["commits"][str(number)]["sha"], "#" + str(number))

    def paragraph(body):
        text = re.sub(r"#([0-9]+)", lambda m: landed(m[1]), escape(body))
        return f"<p>{text}</p>"

    def link(article):
        number = str(article["pr"])
        target = article["evidence"]
        if target in ("jobs", "completed"):
            run = one((r for r in s["runs"].values()
                       if r["sha"] == s["commits"][number]["sha"]), "run for #" + number)
            if target == "completed":
                check(run["result"] == "success", "Story needs completed verification")
                return runlink(run, "Full verification passed") + "."
            return (joblink(run, PROOF, "Certificate job") + " " + status(job(run, PROOF)) + ". " +
                    joblink(run, FULL, "Full verification") + " " + status(job(run, FULL)) + " at capture.")
        fields(target, "ref path label")
        revision = s["compiler"] if target["ref"] == "snapshot" else s["commits"][number]["sha"]
        check(target["ref"] in ("snapshot", "landed"), "Unknown story source")
        return gh(target["path"], target["label"], revision)

    entries = []
    seen = set()
    for article in stories["landed"]:
        fields(article, "pr title paragraphs evidence note")
        number = article["pr"]
        check(type(number) is int and number not in seen, "Invalid story number")
        seen.add(number)
        stamp = time(s["commits"][str(number)]["landed"], False)
        body = "\n".join(map(paragraph, article["paragraphs"]))
        citation = link(article) + (" " + escape(article["note"]) if article["note"] else "")
        entries.append(f'''<article id="change-{number}"><p class="kicker">{stamp} · Landed {landed(number)}</p>
<h2>{escape(article["title"])}</h2>{body}<p class="meta">{citation}</p></article>''')
    work = stories["experimental"]
    fields(work, "title body links")
    references = " · ".join(gh(path, label, s["compiler"]) for path, label in work["links"])
    destination = "#dashboard" if offline else "../dashboard/"
    heading = "h2" if offline else "h1"
    return f'''<header id="changelog"><div class="byline"><span>Engineering notes · {time(s['as_of'])}</span>{a(destination,'Compiler dashboard')}</div>
<{heading}>Engineering changelog</{heading}>
<p class="lede">Recent changes to the Rust-to-JavaScript compiler and the checks behind it.</p></header>
<div class="notes group">{''.join(entries)}
<article id="work-ahead"><p class="kicker">Work ahead · Experimental</p>
<h2>{escape(work["title"])}</h2>
{paragraph(work["body"])}
<p>{references}</p></article></div>'''


def page(title,body,origin,offline,section='dashboard'):
    logo=origin['logo'] if offline else '../vetch-wordmark.svg'
    prefix=LIVE if offline else '..'
    nav=a((('#changelog' if offline else '../changelog/') if section=='dashboard' else '../dashboard/'), 'Changelog' if section=='dashboard' else 'Dashboard')
    styles=('<style>'+origin['css']+'</style>' if offline else
            '<link rel="stylesheet" href="../style.css"><link rel="stylesheet" href="../site-header.css"><link rel="stylesheet" href="../dashboard/progress.css"><link rel="icon" href="../vetch-pod.svg" type="image/svg+xml">')
    policy=("default-src 'none'; style-src 'unsafe-inline'; img-src data:; object-src 'none'; form-action 'none'; base-uri 'none'" if offline else origin['policy'])
    script='' if offline or section!='dashboard' else '<script type="module" src="../scanner/run.mjs"></script>'
    return f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta data-vetch-network="same-origin" http-equiv="Content-Security-Policy" content="{policy}">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} · Vetch</title>
{styles}
</head>
<body id="top">
<a class="jump" href="#dashboard">Skip to content</a>
<nav class="vetch-site-header" aria-label="Site">
<a class="vetch-site-logo" href="{prefix}/" aria-label="Vetch home"><img src="{logo}" width="108" height="26" alt="Vetch"></a>
<div class="vetch-site-links">{a(prefix+"/#register","Demos")}{a(prefix+"/architecture/","Architecture")}{a(prefix+"/sizes/#build-types","Build sizes")}{a(REPO,"GitHub")}</div>
</nav>
<main id="dashboard" class="report" tabindex="-1">
{body}
<footer><a href="#top">Back to top</a>{nav}{a(prefix+"/#register","All demos")}</footer>
</main>
{script}
</body></html>
'''

def build(d,assets,out,preview=None):
    sources=d['source']['assets']
    def asset(p):
        return exact(assets,sources,p)
    check(asset('CNAME').strip()==b'vetch.dev','Pages CNAME')
    for mode in json.loads(asset('scanner/measurements.json')):
        for file,stats in mode['files'].items():
            name=file[3:] if file.startswith('../') else 'scanner/'+file
            check(hashlib.sha256(asset(name)).hexdigest()==stats['sha256'],'Published scanner receipt mismatch')
    published=hashlib.sha256(asset('dist/scanner.mjs')).hexdigest()
    check(all(route['module']['sha256']!=published for route in d['comparison']['scanner'].values()),'Revisit note on demo bytes')
    css=Path(__file__).with_name('progress.css').read_text(encoding='utf-8')
    policy=re.search('http-equiv="Content-Security-Policy" content="([^"]+)"',asset('index.html').decode()).group(1)
    origin=dict(policy=policy,logo='data:image/svg+xml;base64,'+base64.b64encode(asset('vetch-wordmark.svg')).decode(),
                css=asset('style.css').decode()+asset('site-header.css').decode()+css)
    (out/'dashboard').mkdir(exist_ok=True,parents=True)
    (out/'changelog').mkdir(exist_ok=True,parents=True)
    def html(path, content):
        path.write_bytes(content.encode())
    html(out/'dashboard/index.html', page('Compiler progress',dashboard(d,False),origin,False))
    html(out/'changelog/index.html', page('Engineering changelog',notes(d,False),origin,False,'changelog'))
    html(out/'dashboard/progress.css', css)
    (out/'dashboard/evidence.json').write_bytes(canonical(d))
    if preview:
        contents=dashboard(d,True)+'<hr>'+notes(d,True)
        html(preview, page('Compiler progress and engineering notes',contents,origin,True))

def audit_links(pages,site):
    for page in sorted(pages.glob('*/index.html')):
        page_path=page.relative_to(pages).as_posix()
        urls=re.findall(r'(?:href|src)="([^"]+)"',page.read_text(encoding='utf-8'))
        for link in urls:
            parsed=urlparse(urljoin('https://vetch.test/'+page_path,link))
            if parsed.netloc=='github.com':
                check(parsed.scheme == 'https' and (parsed.path == '/jonathanKingston/vetch' or parsed.path.startswith('/jonathanKingston/vetch/')),'Unexpected external link')
                continue
            check(parsed.netloc=='vetch.test','Unexpected host')
            path=parsed.path.lstrip('/')
            if not path or path.endswith('/'):path+='index.html'
            file=pages/path if (pages/path).is_file() else site/path
            check(file.is_file(),'Missing '+path)
            if parsed.fragment:
                check('id="'+parsed.fragment+'"' in file.read_text(encoding='utf-8'),'Missing fragment '+parsed.fragment)


HERE = Path(__file__).resolve().parent
SNAPSHOTS = HERE / "snapshots"
LINKS = ('<p><a href="dashboard/#dashboard">Compiler progress</a> · '
         '<a href="changelog/#changelog">Engineering changelog</a></p>')
ANCHOR = '<a href="architecture/#proof-coverage">How verification works</a></p>'


def homepage(original):
    check(original.count(ANCHOR) == 1, "Review the homepage navigation")
    if LINKS not in original:
        original = original.replace(ANCHOR, ANCHOR + LINKS)
    check(original.count(ANCHOR + LINKS) == 1 and
          original.count('href="dashboard/') == original.count('href="changelog/') == 1,
          "Duplicate or relocated dashboard links")
    return original


def inputs(entries, folder, checkout=None):
    # A normal clone has the pinned objects on main and gh-pages. No live fetch.
    for path, oid in entries.items():
        if checkout is None:
            proc = subprocess.run(["git", "cat-file", "blob", oid], cwd=HERE,
                                  capture_output=True, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
            check(proc.returncode == 0, f"Missing {path} ({oid}). Use a full clone with gh-pages history.")
            data = proc.stdout
        else:
            data = (checkout / path).read_bytes()
            # #418 and an existing reviewed Pages checkout may already have the two links.
            if path == "index.html" and blob(data) != oid:
                candidate = data.replace((ANCHOR + LINKS).encode(), ANCHOR.encode(), 1)
                check(homepage(candidate.decode()).encode() == data, "Homepage links changed")
                data = candidate
        check(blob(data) == oid, "Unexpected Git blob " + path)
        target = folder / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)


def snapshot_name(data):
    return data["source"]["as_of"].replace("-", "").replace(":", "")


def load_snapshot(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    check(canonical(data) == raw, "Snapshot must be canonical JSON")
    validate(data)
    return data


def history(root=SNAPSHOTS):
    snapshots = []
    previous = None
    for folder in sorted(root.iterdir()):
        check(folder.is_dir() and {p.name for p in folder.iterdir()} == {"evidence.json", "outputs.json"},
              "Expected only compact evidence and output digests in each snapshot")
        data = load_snapshot(folder / "evidence.json")
        if previous is not None:
            successor(previous, data["source"])
        previous = data["source"]
        check(folder.name == snapshot_name(data), "Mismatched capture date")
        hashes = json.loads((folder / "outputs.json").read_bytes())
        fields(hashes, "index.html dashboard/index.html dashboard/evidence.json dashboard/progress.css "
                       "changelog/index.html reading-copy.html")
        for value in hashes.values():
            digest(value)
        check(hashes["dashboard/evidence.json"] == sha(canonical(data)), "Historical evidence changed")
        snapshots.append(folder)
    return snapshots


def generate(path, target, preview, scratch, site=None, compiler=None):
    d = load_snapshot(path)
    assets = scratch / "assets"
    source = scratch / "compiler"
    inputs(d["source"]["assets"], assets, site)
    inputs(d["source"]["inputs"], source, compiler)
    check(registration(d["source"], d["coverage"], source) == d["registration"],
          "Snapshot differs from the pinned compiler inventory")
    build(d, assets, target, preview)
    home = homepage((assets / "index.html").read_text(encoding="utf-8"))
    (target / "index.html").write_bytes(home.encode())
    audit_links(target, assets)
    files = {p.relative_to(target).as_posix(): sha(p.read_bytes()) for p in target.rglob("*") if p.is_file()}
    return {**files, "reading-copy.html": sha(preview.read_bytes())}


def run(args):
    previous = history()
    check(bool(args.archives) == bool(args.record), "Recording requires --record PINS --archives DIRECTORY")
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        if args.record:
            pin = json.loads(args.record.read_bytes())
            validate_source(pin)
            if previous:
                successor(load_snapshot(previous[-1] / "evidence.json")["source"], pin)
            source = scratch / "source"
            inputs(pin["inputs"], source, args.compiler)
            data = extract(pin, args.archives, source)
            folder = SNAPSHOTS / snapshot_name(data)
            path = scratch / "evidence.json"
            path.write_bytes(canonical(data))
        else:
            check(previous, "No snapshots found")
            folder = previous[-1]
            path = folder / "evidence.json"
        pages, copy = scratch / "pages", scratch / "reading-copy.html"
        outputs = generate(path, pages, copy, scratch, args.site, args.compiler)
        if args.record:
            folder.mkdir()
            (folder / "evidence.json").write_bytes((pages / "dashboard/evidence.json").read_bytes())
            (folder / "outputs.json").write_bytes(canonical(outputs))
        else:
            check(canonical(outputs) == (folder / "outputs.json").read_bytes(),
                  "Unreviewed output drift. Review the generator or capture a new snapshot.")
        if args.check and args.site:
            for name in outputs:
                if name != "reading-copy.html":
                    check((args.site / name).read_bytes() == (pages / name).read_bytes(),
                          "Staged page drift: " + name)
        if args.out:
            check(not args.out.exists(), "Use a new output directory outside the site")
            shutil.copytree(pages, args.out)
        if args.preview:
            with args.preview.open("xb") as f:
                f.write(copy.read_bytes())
    print(f"{folder.name} verified, five site files and one script-free reading copy")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="Rebuild the latest capture and verify its digests")
    mode.add_argument("--out", type=Path, help="Write five reviewed site paths to a fresh directory")
    mode.add_argument("--record", type=Path, metavar="PINS", help="Extract and append a new capture")
    p.add_argument("--archives", type=Path, help="Directory of numeric artifact ZIPs for --record")
    p.add_argument("--preview", type=Path, help="Also save the script-free reading copy")
    p.add_argument("--site", type=Path, help="Use materialized Pages files. With --check compare the staged pages too.")
    p.add_argument("--compiler", type=Path, help="Use a materialized compiler revision for the inventory")
    try:
        run(p.parse_args())
    except (ValueError, OSError, TypeError, KeyError, AttributeError) as e:
        p.error(str(e))
