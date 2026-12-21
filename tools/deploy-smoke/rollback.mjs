import assert from "node:assert/strict";
import {copyFile, cp, mkdir, mkdtemp, readFile, rm} from "node:fs/promises";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {count} from "./interact.mjs";
import {serve, sha, withBrowser} from "./server.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const [input, option] = process.argv.slice(2);
const withAeneas = option === "--aeneas";
const stale = withAeneas ? undefined : option;
const sequence = ["legacy", "shared", "legacy"];
if (withAeneas) sequence.push("aeneas", "legacy");
else console.log("UNVERIFIED Aeneas counter (supply --aeneas with a full compiler build)");
const js = "dist/counter.mjs";
const declarations = "dist/counter.d.mts";
const pair = [js, declarations];
if (!input || process.argv.length > 4 || (stale && !pair.includes(stale))) {
  throw Error("Usage: npm run rollback -- /absolute/path/to/dist [--aeneas|dist/counter.mjs|dist/counter.d.mts]");
}
const dist = resolve(process.env.INIT_CWD ?? ".", input);
const oracle = resolve(dist, "../target/legacy-reference/dist");
const artifact = (backend, file) => join(backend === "legacy" ? oracle : dist,
  file.replace("dist/counter", backend === "aeneas" ? "counter-aeneas" : "counter"));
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

const site = await mkdtemp(join(tmpdir(), "vetch-rollback-"));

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
    for (const file of pair) await copyFile(artifact(backend, file), join(site, file));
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
  await mkdir(join(site, "dist"));
  await mkdir(join(site, "browser"));
  for (const file of ["index.html", "main.mjs", "host.mjs"]) {
    await copyFile(join(root, "browser", file), join(site, "browser", file));
  }
  for (const file of ["host.mjs", "scalar.mjs"]) await copyFile(join(dist, file), join(site, "dist", file));
  await cp(join(root, "node_modules/d3-format"), join(site, "node_modules/d3-format"), {recursive: true});
  await withBrowser(browser => serve(site, "/vetch/", (base, requests) => cycle(browser, base, requests), policy));
} finally {
  await rm(site, {recursive: true, force: true});
}
