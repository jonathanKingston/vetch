import assert from "node:assert/strict";
import {execFile} from "node:child_process";
import {promisify} from "node:util";
import {copyFile, cp, mkdir, mkdtemp, readFile, rm} from "node:fs/promises";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {count} from "./interact.mjs";
import {serve, sha, withBrowser} from "./server.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const [input, ...options] = process.argv.slice(2);
const withAeneas = options.includes("--aeneas");
const withInstaller = options.includes("--installer");
const negative = options.filter(x => !["--aeneas", "--installer"].includes(x));
const [stale] = negative;
const sequence = ["legacy", "shared", "legacy"];
if (withAeneas) sequence.push("aeneas", "legacy");
else console.log("UNVERIFIED Aeneas counter (supply --aeneas with a full compiler build)");
const js = "dist/counter.mjs";
const declarations = "dist/counter.d.mts";
const pair = [js, declarations];
if (!input || options.length !== new Set(options).size || negative.length > 1 ||
    (stale && !pair.includes(stale)) || (withAeneas && (stale || withInstaller))) {
  throw Error("Usage: npm run rollback -- /absolute/path/to/legacy-dist [--installer] [--aeneas|dist/counter.mjs|dist/counter.d.mts]");
}
const dist = resolve(process.env.INIT_CWD ?? ".", input);
const modules = {legacy: "counter", shared: "counter-shared-llbc", aeneas: "counter-aeneas"};
const artifact = (backend, file) => join(dist, file.replace("dist/counter",
  modules[backend]));
const expected = {};
for (const backend of new Set(sequence)) {
  expected[backend] = {};
  for (const file of pair) {
    const bytes = await readFile(artifact(backend, file));
    assert.ok(bytes.length);
    expected[backend][file] = sha(bytes);
  }
}
for (const file of pair) assert.notEqual(expected.legacy[file], expected.shared[file], file);

const work = await mkdtemp(join(tmpdir(), "vetch-rollback-"));
const site = join(work, "site");
const stage = join(work, "stage");
const installerFiles = ["host.mjs", "scalar.mjs", "counter.mjs", "counter.d.mts",
  "counter-shared-llbc.mjs", "counter-shared-llbc.d.mts"];
const run = promisify(execFile);

async function prepareInstaller() {
  await mkdir(join(stage, "dist/default"), {recursive: true});
  await mkdir(join(stage, "proof"), {recursive: true});
  for (const file of installerFiles) await copyFile(join(dist, file), join(stage, "dist", file));
  for (const file of ["counter.mjs", "scalar.mjs"]) {
    await copyFile(join(stage, "dist", file), join(stage, "dist/default", file));
  }
  // These tracked files exercise publication and rollback only;
  // this focused replay does not regenerate or kernel-check certificates.
  await cp(join(root, "proof/generated"), join(stage, "proof/generated"), {recursive: true});
  await copyFile(join(root, "proof/generated/Counter.lean"), join(stage, "Counter.lean"));
}

async function publish(backend) {
  if (!withInstaller) {
    for (const file of pair) await copyFile(artifact(backend, file), join(site, file));
    return;
  }
  await run("python3", [join(root, "tools/install_backend.py"),
    backend === "shared" ? "counter" : "default", site, stage, join(work, "unused"), ...installerFiles]);
  for (const file of ["host.mjs", "scalar.mjs"]) {
    assert.equal(sha(await readFile(join(site, "dist", file))), sha(await readFile(join(dist, file))));
  }
  const fallback = join(site, "dist/default/counter.mjs");
  if (backend === "shared") assert.equal(sha(await readFile(fallback)), expected.legacy[js]);
  else await assert.rejects(readFile(fallback), {code: "ENOENT"});
}

function policy(file) {
  // Keep stable dependencies warm. Mutable URLs need revalidation at each visit.
  if (file !== stale && (pair.includes(file) || file.endsWith(".html"))) {
    return "public, max-age=0, must-revalidate";
  }
  return "public, max-age=600";
}

async function cycle(browser, base, requests) {
  const page = await browser.newPage();
  page.setDefaultTimeout(6000);
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  page.on("requestfailed", request => errors.push(request.url()));
  for (const [i, backend] of sequence.entries()) {
    await publish(backend);
    requests.length = 0;
    // Capture the import itself. Refetching the URL could hide stale executed JS.
    const [module] = await Promise.all([
      page.waitForResponse(r => r.url() === base + js && r.request().resourceType() === "script"),
      page.goto(base + "browser/"),
    ]);
    assert.ok(module.ok());
    const actual = {[js]: sha(await module.body())};
    await count(page);
    // Browsers don't load type declarations as part of the module graph.
    const bytes = await page.evaluate(async url => {
      const response = await fetch(url);
      if (!response.ok) throw Error(response.status + " " + url);
      return Array.from(new Uint8Array(await response.arrayBuffer()));
    }, base + declarations);
    actual[declarations] = sha(Buffer.from(bytes));
    assert.deepEqual(errors, []);
    assert.deepEqual(requests.filter(r => r.status >= 400), []);
    for (const file of pair) {
      assert.equal(actual[file], expected[backend][file],
        backend + " stale served " + file + " received " + actual[file]);
    }
    // Check both sides of the cache policy using origin traffic, independently of hashes.
    assert.equal(requests.some(r => r.file === "browser/main.mjs"), i === 0, "entry dependencies must stay warm");
    for (const file of pair) assert.ok(requests.some(r => r.file === file && (r.status === 200 || r.status === 304)), file);
    console.log("PASS", backend, "served JS", actual[js], "declarations", actual[declarations]);
    await page.goto("about:blank");
  }
  assert.ok(!stale, "negative cache control unexpectedly passed");
}

try {
  await mkdir(join(site, "dist"), {recursive: true});
  if (withInstaller) await prepareInstaller();
  await mkdir(join(site, "browser"));
  for (const file of ["index.html", "main.mjs", "host.mjs"]) {
    await copyFile(join(root, "browser", file), join(site, "browser", file));
  }
  for (const file of ["host.mjs", "scalar.mjs"]) await copyFile(join(dist, file), join(site, "dist", file));
  await cp(join(root, "node_modules/d3-format"), join(site, "node_modules/d3-format"), {recursive: true});
  await withBrowser(async browser => {
    for (const prefix of ["/", "/vetch/"]) {
      await serve(site, prefix, (base, requests) => cycle(browser, base, requests), policy);
    }
  });
} finally {
  await rm(work, {recursive: true, force: true});
}
