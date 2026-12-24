import assert from "node:assert/strict";
import {resolve} from "node:path";
import {demos, builds, assetPath, sizeIndex, reportMatrix, guitarTake, stream} from "./inventory.mjs";
import {serve, withBrowser} from "./server.mjs";
import {guardedPage} from "./origin.mjs";
import {interact} from "./interact.mjs";

const pages = process.argv.includes("--pages");
const routes = Object.keys(demos).filter(route => !pages || route !== stream);
const central = source => pages && (sizeIndex.includes(source) || source === "browser/todo-wasm/");
const linksSelector = 'body a[href]:not(.vetch-wordmark, .vetch-site-logo, .brand)';
const errors = [];
const covered = new Map();
const origins = ["/", "/vetch/"];
const bundle = process.argv[2];
const strict = process.argv.includes("--require-parity");
if (!bundle || process.argv.length !== 3 + Number(strict) + Number(pages)) throw Error("Pass the deployable site directory");
const directory = resolve(process.env.INIT_CWD ?? ".", bundle);

function initial(target) {
  const demo = demos[target.split("#")[0]];
  return {target, mode: demo.initial ?? Object.keys(demo.engines)[0]};
}

function expected(source) {
  // Both layouts have a featured gallery and additional demos linked elsewhere.
  const secondary = ["browser/", "scanner/", "bytecode/", "sound/fixed/", "dither/", "lean/primes/"];
  if (source === "") {
    const gallery = routes.filter(route => !secondary.includes(route) && route !== guitarTake);
    if (pages) return [...gallery, "dither/"].map(initial);
    return [...gallery, "lean/", "city-traffic/", "music/", "sequencer/", guitarTake,
      "glitch/", "sound/"].map(initial);
  }
  if (pages && source === "sizes/") {
    // The summary lists the four compiler lanes. Detail tables also include references.
    const table = sizeIndex.flatMap(builds);
    table.push({...initial("ci-explorer/report-model/"), label: /^Run the Wasm report model$/});
    return table;
  }
  if (source === "sizes/") return sizeIndex.map(route => initial(route + "#build-sizes"));
  const links = central(source) ? [] : builds(source);
  if (source === "sequencer/") links.push(initial(guitarTake));
  if (source === guitarTake) links.push(initial("sequencer/"));
  if (source === stream) links.push(initial("commonmark-lab/"));
  if (pages && source === "ci-explorer/report-model/") links.push(initial("ci-explorer/"));
  if (source === "glitch/") links.push(initial("dither/"));
  if (source === "lean/") links.push(initial("lean/primes/"));
  if (source === "lean/primes/") links.push(initial("lean/"));
  if (source === "music/") links.push(initial("sequencer/"));
  if (source === "sound/") links.push(initial("sound/fixed/"), initial("sequencer/"));
  if (source === "sound/fixed/") links.push(initial("sound/"));
  if (source === "browser/todo/") links.push(initial("browser/todo-wasm/"));
  if (source === "browser/todo-wasm/") links.push(initial("browser/todo/"));
  if (source === "csv/") {
    for (const mode of Object.keys(demos[source].engines)) {
      const {label} = builds(source).find(link => link.mode === mode);
      links.push({mode, label, target: source + "?fixture=benchmark&backend=" + mode});
    }
  }
  return links;
}

async function openSource(page, base, source) {
  await page.goto(base + source);
  if (source === "csv/") {
    await page.click("#results > summary");
    await page.waitForSelector("#metrics a");
  }
  if (pages && source === "sizes/") {
    const missing = await page.locator("td").evaluateAll(cells => cells
      .filter(cell => cell.textContent.trim() === "Not built").map(cell => {
        if (cell.querySelector("a, button")) throw Error("Clickable Not built cell");
        return [cell.parentElement.querySelector("th").textContent, cell.cellIndex];
      }));
    assert.deepEqual(missing, [["TodoMVC", 3], ["TodoMVC", 4],
      ...[1, 3, 4].map(column => ["Full report model (lab)", column])]);
  }
  if (demos[source] && !central(source) && !demos[source].hostOnly) {
    const sizes = page.locator("#build-sizes, #build");
    await sizes.waitFor();
    const missing = await sizes.locator("li").evaluateAll(items =>
      items.filter(li => li.textContent.includes("Not built")).map(li => {
        if (li.querySelector("a,button")) throw Error("Clickable Not built entry");
        return li.textContent.replace("Not built", "").trim();
      }));
    assert.deepEqual(missing, demos[source].unavailable ?? [], source + " unavailable builds");
    if (demos[source].directOnly) assert.match(await sizes.innerText(), demos[source].directOnly);
  }
  return page.locator(linksSelector).evaluateAll((anchors, source) =>
    anchors.map((a, index) => ({
      index, raw: a.getAttribute("href"), url: a.href,
      text: a.getAttribute("aria-label")?.match(/^(?:Run|Play) [^:]+: (.*)$/)?.[1] ??
        (a.querySelector("span") ?? a).textContent.trim(), build: !!a.closest("#build-sizes, #build.vetch-builds"),
    })).filter(({raw, build}) =>
      !(source === "browser/" && raw === "../") && !raw.startsWith("#") && !["architecture/", "../architecture/", "../../architecture/",
        "../sizes/", "source/"].includes(raw) && (!/^https?:/.test(raw) || /[?&](mode|engine|backend|clock)=/.test(raw)) &&
      (build ? !/\.(json|rs|gz|txt|mjs)$/.test(raw) : /\/($|#build-sizes)|\?|take\.html$/.test(raw))), source);
}

function inventory(base, source, anchors) {
  const remaining = expected(source);
  const jobs = [];
  for (const anchor of anchors) {
    assert.ok(!anchor.raw.startsWith("/") && anchor.url.startsWith(base), anchor.raw);
    const target = anchor.url.slice(base.length);
    const index = remaining.findIndex(item => item.target === target &&
      (anchor.build ? item.label?.test(anchor.text) : !item.label || item.label.test(anchor.text)));
    assert.ok(index >= 0, source + " unexpected link " + JSON.stringify(anchor));
    jobs.push({...remaining.splice(index, 1)[0], anchor, source});
  }
  assert.deepEqual(remaining, [], source + " missing links");
  return jobs;
}

function checkAssets(route, mode, requests) {
  const {engines, ui} = demos[route];
  const files = value => value.split(" ").map(file => assetPath(route, file));
  const possible = Object.values(engines).flatMap(files);
  const required = new Set(mode === "all" ? possible : files(engines[mode]));
  if (ui) required.add(route + ui);
  const actual = new Set(requests.map(r => r.file).filter(file =>
    possible.includes(file) || /\.(wasm|bin)$/i.test(file)));
  assert.deepEqual(actual, required, route + mode + " engine requests");
  return [...actual];
}

async function click(page, base, requests, {source, anchor, target, mode}) {
  const issues = [];
  page.on("pageerror", e => issues.push(e.message));
  page.on("requestfailed", r => {
    const reason = r.failure()?.errorText;
    if (reason !== "net::ERR_ABORTED" || /\.(wasm|bin)(\?|$)/.test(r.url())) {
      issues.push(r.url() + " " + reason);
    }
  });
  page.on("response", r => {
    if (r.status() >= 400 || !r.url().startsWith(base)) issues.push(r.status() + " " + r.url());
  });
  requests.length = 0;
  const route = target.split(/[?#]/)[0];
  const demo = demos[route];
  let navigation;
  if (anchor) {
    await openSource(page, base, source);
    const link = page.locator(linksSelector).nth(anchor.index);
    assert.equal(await link.getAttribute("href"), anchor.raw);
    const details = link.locator("xpath=ancestor::details[not(@open)]");
    if (await details.count()) await details.first().locator(":scope > summary").click();
    [navigation] = await Promise.all([
      page.waitForEvent("response", r => r.request().isNavigationRequest()), link.click(),
    ]);
  } else {
    // The glitch selector has deep links but no individual build anchors.
    navigation = await page.goto(base + target);
  }
  assert.equal(navigation.url(), (base + target).split("#")[0]);
  await page.waitForLoadState("domcontentloaded");
  assert.ok(page.url().startsWith(base));
  assert.equal(new URL(page.url()).pathname, new URL(base + route).pathname);
  const start = requests.findLastIndex(r => r.file === (route === guitarTake ? route : route + "index.html"));
  assert.ok(start >= 0, "Missing navigation");
  const selection = demo.values?.[mode] ?? mode;
  if (demo.control) {
    // Some workers populate initially empty selectors after DOMContentLoaded.
    await page.waitForFunction(([selector, value]) =>
      document.querySelector(selector)?.value === value, [demo.control, selection]);
  }
  await interact(page, route, mode);
  await page.waitForLoadState("networkidle");
  if (demo.control) assert.equal(await page.inputValue(demo.control), selection);
  assert.deepEqual(issues, []);
  assert.deepEqual(requests.filter(r => r.status !== 200), []);
  const files = checkAssets(route, mode, requests.slice(start));
  const prefix = new URL(base).pathname;
  covered.get(prefix).add(route + ":" + mode);
  console.log(anchor ? "CLICK" : "DIRECT", prefix + (source || "home"), "→", target, mode, ...files);
}

async function run(browser, prefix) {
  const jobs = [];
  covered.set(prefix, new Set());
  await serve(directory, prefix, base => guardedPage(browser, base, async page => {
    await page.goto(base);
    await page.click('a[href="architecture/"]');
    assert.equal(page.url(), base + "architecture/");
    await page.click('nav a[href="../#register"]');
    await page.waitForSelector("#register");
    for (const source of ["", "sizes/", ...routes]) {
      const anchors = await openSource(page, base, source);
      jobs.push(...inventory(base, source, anchors));
    }
  }));
  const clicks = jobs.length;
  for (const source of routes.filter(route => demos[route].selectorOnly)) {
    const {engines, param, initial} = demos[source];
    for (const mode of Object.keys(engines).filter(key => key !== initial)) {
      jobs.push({source, mode, target: source + "?" + param + "=" + mode});
    }
  }
  const direct = jobs.length - clicks;
  // Independent servers keep worker requests and navigation evidence separate.
  await Promise.all(Array.from({length: 3}, () => serve(directory, prefix, async (base, requests) => {
    while (jobs.length) {
      const job = jobs.shift();
      try {
        await guardedPage(browser, base, page => click(page, base, requests, job));
      } catch (error) {
        const message = prefix + job.source + " → " + job.target + " " + error.message;
        errors.push(message);
        console.error("FAIL", message);
      }
    }
  })));
  console.log(prefix, clicks, "clicks and", direct, "direct modes across", routes.length, "demos");
}

await withBrowser(async browser => {
  for (const prefix of origins) await run(browser, prefix);
});
const confirmed = new Set([...covered.get("/")].filter(key => covered.get("/vetch/").has(key)));
const {gaps, unverified} = reportMatrix(confirmed);
if (errors.length) throw Error(errors.length + " failed clicks");
assert.deepEqual(unverified, [], "Missing mode interactions");
if (strict && gaps) throw Error(gaps + " demo routes lack production parity");
console.log("All enabled interactions completed on both mounts. Zero automatic cross-origin requests.");
