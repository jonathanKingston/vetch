// Run with Playwright and Chromium installed, against the loopback preview in CI.md:
// node tools/deploy-smoke/defaults.mjs http://127.0.0.1:8000/
import assert from "node:assert/strict";
import {chromium} from "playwright";

const base = new URL(process.argv[2]);
assert.ok(["127.0.0.1", "localhost", "[::1]"].includes(base.hostname));
const demos = [
  // Particles uses a shared Wasm UI. Its handwritten JS reference has ID 1.
  ["particles/", "2", ["ui.wasm", "unsigned.mjs"], "0", "particles.wasm"],
  ["glitch/", "js", ["emitted.mjs"], "wasm", "glitch.wasm"],
  ["sound/fixed/", "js", ["emitted.mjs"], "wasm", "fixed.wasm"],
];

async function check(browser, [route, emitted, initial, direct, wasm]) {
  const page = await browser.newPage({reducedMotion: "reduce", serviceWorkers: "block"});
  try {
    const files = new Set(), errors = [];
    page.on("pageerror", error => errors.push(error.message));
    page.on("response", response => {
      if (!response.ok()) errors.push(response.url());
    });
    await page.route("**/*", interception => {
      const url = new URL(interception.request().url());
      if (url.origin !== base.origin) {
        errors.push(url.href);
        return interception.abort();
      }
      files.add(url.pathname.split("/").at(-1));
      return interception.continue();
    });
    await page.goto(new URL(route, base).href, {waitUntil: "networkidle"});
    const engine = page.locator("#engine");
    assert.equal(await engine.inputValue(), emitted, route);
    assert.match(await engine.locator("option:checked").innerText(), /^Emitted (JS|JavaScript)$/);
    const kernels = [...files].filter(name =>
      /\.(wasm|bin)$/.test(name) || /^(emitted|unsigned|reference|jsvm|wasmvm)\.mjs$/.test(name));
    assert.deepEqual(new Set(kernels), new Set(initial), route);

    if (route === "particles/") {
      await page.press("#spin", "Home");
      assert.equal(await page.inputValue("#spin"), "-32");
      assert.equal(await page.innerText("#play"), "Resume");
    } else if (route === "glitch/") {
      await page.click('[data-preset="chroma"]');
      assert.equal(await page.inputValue("#seed"), "2281");
    } else {
      await page.selectOption("#source", "noise");
      assert.equal(await page.inputValue("#source"), "noise");
    }
    const state = () => page.locator("#spin, #play, #seed, #source, #cutoff")
      .evaluateAll(controls => controls.map(el => [el.value, el.textContent]));
    const before = await state();
    await Promise.all([
      page.waitForResponse(new URL(route + wasm, base).href),
      engine.selectOption(direct),
    ]);
    if (route === "particles/") {
      await page.locator("#status").filter({hasText: "Direct Wasm"}).waitFor();
    } else if (route === "glitch/") {
      await page.locator("#status").filter({hasText: "Using Direct Wasm"}).waitFor();
    } else {
      await page.waitForSelector("#play:enabled");
    }
    assert.equal(await engine.inputValue(), direct, route);
    assert.deepEqual(await state(), before, route);
    assert.deepEqual(errors, [], route);
    console.log(route, "emitted by default, direct Wasm on demand, controls retained");
  } finally {
    await page.close();
  }
}

const browser = await chromium.launch();
try {
  for (const demo of demos) await check(browser, demo);
} finally {
  await browser.close();
}
