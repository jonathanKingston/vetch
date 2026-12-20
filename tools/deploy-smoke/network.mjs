import assert from "node:assert/strict";
import {glob} from "node:fs/promises";
import {resolve} from "node:path";
import {demos, assetPath, sizeIndex, guitarTake} from "./inventory.mjs";
import {interact} from "./interact.mjs";
import {guardedPage} from "./origin.mjs";
import {serve, withBrowser, sha} from "./server.mjs";

const input = process.argv[2];
if (!input || process.argv.length !== 3) throw Error("Pass the static deployment directory");
const directory = resolve(process.env.INIT_CWD ?? ".", input);
const routes = [];
for await (const file of glob("**/index.html", {cwd: directory})) {
  routes.push(file.slice(0, -"index.html".length));
}
// The public Pages bundle is smaller than the preview. Keep a minimum
// inventory, and visit any additional routes even before they have mode tests.
for (const route of ["", "architecture/", "sizes/", "browser/todo-wasm/", ...sizeIndex]) {
  assert.ok(routes.includes(route), "Missing " + route + "index.html");
}

if (routes.includes("sequencer/")) routes.push(guitarTake);

function switches(route) {
  const demo = demos[route];
  if (!demo?.control) return [];
  if (route === "bytecode/") return ["wasm"];
  if (route === "sound/") return ["wasm", "js"]; // Inline handwritten comparison.
  const keys = Object.keys(demo.engines);
  return keys.filter(key => key !== (demo.initial ?? keys[0]));
}

// A page may allow its own origin, or no connections at all. Without
// connect-src, the browser falls back to default-src.
function sameOriginOnly(value) {
  const directive = name => value.split(";").map(part => part.trim().split(/\s+/))
    .find(([key]) => key?.toLowerCase() === name)?.slice(1).join(" ");
  const sources = directive("connect-src") ?? directive("default-src");
  return sources === "'self'" || sources === "'none'";
}

async function check(browser, base, requests, route, mode, outputs) {
  await guardedPage(browser, base, async (page, workers) => {
    const errors = [];
    page.on("pageerror", error => errors.push(error.message));
    page.on("response", r => {
      if (!r.ok() || !r.url().startsWith(base)) errors.push(r.status() + " " + r.url());
    });
    requests.length = 0;
    if (new URL(base).pathname === "/vetch/") await page.setViewportSize({width: 375, height: 812});
    await page.goto(base + route, {waitUntil: "networkidle"});
    const policy = await page.locator('meta[http-equiv="Content-Security-Policy" i]')
      .evaluateAll(nodes => nodes.map(node => node.content));
    assert.ok(policy.some(sameOriginOnly),
      "Missing self-only connection policy on " + page.url());
    const demo = demos[route];
    if (mode) {
      const selection = demo.values?.[mode] ?? mode;
      assert.notEqual(await page.inputValue(demo.control), selection, "Expected a live switch");
      const engine = demo.engines[mode];
      // The decimal parser starts with all four engines in memory.
      const file = engine && route !== "bytecode/" ? assetPath(route, engine.split(" ")[0]) : null;
      await Promise.all([
        file && page.waitForResponse(r => r.url() === base + file && r.ok()),
        route === "bytecode/" ? page.check('input[name=mode][value="' + selection + '"]')
          : page.selectOption(demo.control, selection),
      ]);
    }
    if (demo) {
      const selected = mode ?? demo.initial ?? Object.keys(demo.engines)[0];
      const result = await interact(page, route, selected);
      if (demo.control) assert.equal(await page.inputValue(demo.control), demo.values?.[selected] ?? selected);
      if (result !== undefined) {
        const digest = sha(result);
        const first = outputs.get(route);
        if (first) assert.equal(digest, first.digest, route + selected + " differs from " + first.selected);
        else outputs.set(route, {selected, digest});
      }
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - innerWidth);
      assert.ok(overflow <= 1, route + selected + " horizontal overflow " + overflow);
    }
    // The initial networkidle event has already fired. Keep observing
    // deferred worker and telemetry requests after the interaction.
    if (demo) await page.waitForTimeout(500);
    if (route === "csv/" || route === "commonmark-lab/") {
      assert.ok([...workers].some(url => url.startsWith(base + route) && url.endsWith("/worker.mjs")),
        "No dedicated worker observed for " + route);
    }
    assert.deepEqual(errors, []);
    assert.deepEqual(requests.filter(request => request.status !== 200), []);
    console.log("CHECK", new URL(base + route).pathname, mode ?? "initial",
      "requests", requests.length, "workers", workers.size);
  });
}

await withBrowser(async browser => {
  for (const prefix of ["/", "/vetch/"]) {
    const outputs = new Map();
    const jobs = routes.flatMap(route => [null, ...switches(route)].map(mode => ({route, mode})));
    const total = jobs.length;
    await Promise.all(Array.from({length: 3}, () => serve(directory, prefix, async (base, requests) => {
      while (jobs.length) {
        const {route, mode} = jobs.shift();
        await check(browser, base, requests, route, mode, outputs);
      }
    })));
    console.log(prefix, routes.length, "routes,", total - routes.length, "live switches, zero cross-origin requests");
  }
});
