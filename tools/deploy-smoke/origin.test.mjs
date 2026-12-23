import assert from "node:assert/strict";
import {mkdtemp, rm, writeFile} from "node:fs/promises";
import {tmpdir} from "node:os";
import {join} from "node:path";
import test from "node:test";
import {guardedPage} from "./origin.mjs";
import {serve, withBrowser} from "./server.mjs";

// All destinations are loopback, even if the guard regresses. No worker
// response headers or page CSP are needed for the interception controls.
test("third-party attempts fail before reaching another origin", {timeout: 30000}, async t => {
  const root = await mkdtemp(join(tmpdir(), "vetch-origin-"));
  t.after(() => rm(root, {recursive: true, force: true}));
  await withBrowser(browser => serve(root, "/", async (other, hits) => {
    await writeFile(join(root, "index.html"), '<a href="' + other + 'docs">Docs</a>');
    await writeFile(join(root, "worker.js"), `
      fetch("${other}worker").then(() => postMessage("sent"), () => postMessage("blocked"));
    `);
    await writeFile(join(root, "policy.html"),
      `<meta http-equiv="Content-Security-Policy" content="connect-src 'self'">`);
    await serve(root, "/", async base => {
      await guardedPage(browser, base, async page => {
        await page.goto(base);
        assert.equal(await page.getAttribute("a", "href"), other + "docs");
        // An intentional click is identified without allowing real navigation.
        await page.evaluate(() => document.querySelector("a").onclick = e => {
          e.preventDefault();
          document.title = e.isTrusted ? "intentional" : "synthetic";
        });
        await page.click("a");
        assert.equal(await page.title(), "intentional");
      });
      for (const [kind, path] of [["fetch", ""], ["worker", ""], ["CSP", "policy.html"]]) {
        await assert.rejects(guardedPage(browser, base, async (page, workers) => {
          await page.goto(base + path);
          if (kind === "worker") {
            const result = await page.evaluate(() => new Promise(resolve => {
              new Worker("worker.js").onmessage = event => resolve(event.data);
            }));
            assert.equal(result, "blocked");
            assert.ok(workers.has(base + "worker.js"));
          } else {
            await page.evaluate(url => fetch(url).catch(() => null), other + kind);
          }
          await page.waitForLoadState("networkidle");
        }), error => error.message.includes("Automatic cross-origin traffic") &&
          error.actual?.some(item => item.endsWith(other + kind)));
        assert.deepEqual(hits, [], kind + " left the browser");
      }
    });
  }));
});
