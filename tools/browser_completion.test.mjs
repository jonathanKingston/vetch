import test from "node:test";
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { mkdtemp, readFile } from "node:fs/promises";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { classifySnapshot, waitForCompletion } from "./browser_completion.mjs";
const config = {
  nonce: "fresh",
  url: "http://localhost/doc?run=fresh",
  pending: "Running…",
  expected: "EXACT PASS",
};
const state = {
  nonce: config.nonce,
  href: config.url,
  sawPending: true,
  errors: [],
  text: config.expected,
  outer: '<p id="result">EXACT PASS</p>',
};
test("completion binds fresh navigation, exact element and prior pending state", () => {
  assert.equal(classifySnapshot(state, config), "passed");
  assert.equal(classifySnapshot({ ...state, nonce: "old" }, config), "waiting");
  assert.equal(
    classifySnapshot({ ...state, href: "http://localhost/old" }, config),
    "waiting",
  );
  assert.throws(
    () => classifySnapshot({ ...state, sawPending: false }, config),
    /fresh pending/,
  );
  assert.throws(
    () =>
      classifySnapshot(
        { ...state, outer: '<p id="result"><b>EXACT PASS</b></p>' },
        config,
      ),
    /success element/,
  );
  assert.throws(
    () => classifySnapshot({ ...state, errors: ["boom"] }, config),
    /Document exception/,
  );
  assert.throws(
    () => classifySnapshot({ ...state, text: "Error: hash mismatch" }, config),
    /Document failed/,
  );
  assert.equal(
    classifySnapshot({ ...state, text: config.pending }, config),
    "waiting",
  );
});
test("a streamed opening tag waits only while the initial document is loading", () => {
  const opening = {
    ...state, readyState: "loading", sawPending: false,
    text: "", outer: '<p id="result"></p>',
  };
  assert.equal(classifySnapshot(opening, config), "waiting");
  for (const change of [
    { readyState: "complete" }, { readyState: "interactive" }, { sawPending: true },
    { text: "Error" }, { outer: '<p id="result"><br></p>' },
  ]) assert.throws(() => classifySnapshot({ ...opening, ...change }, config), /Document failed/);
  assert.throws(() => classifySnapshot({ ...opening, errors: ["boom"] }, config), /Document exception/);
});
const chrome = process.env.TEST_CHROME;
test(
  "real asynchronous I/O completes; errors, timeout and stale success fail",
  { skip: !chrome },
  async () => {
    let delayed = 0;
    const server = createServer((req, res) => {
      if (req.url.startsWith("/delayed")) {
        setTimeout(() => {
          delayed++;
          res.end("actual asynchronous bytes");
        }, 750);
        return;
      }
      if (req.url.startsWith("/module")) {
        res.setHeader("Content-Type", "text/javascript");
        res.end("export const value = 7;");
        return;
      }
      res.setHeader("Content-Type", "text/html; charset=utf-8");
      const mode = new URL(req.url, "http://localhost").pathname;
      if (mode === "/timeout") {
        res.write('<!doctype html><body><p id="result">');
        setTimeout(() => res.end("Running…</p>"), 300);
        return;
      }
      res.end(
        `<!doctype html><body><p id="result">${mode === "/stale" ? "EXACT PASS" : "Running…"}</p><script type="module">${mode === "/success" ? `await(await fetch('/delayed')).text();await crypto.subtle.digest('SHA-256',new Uint8Array([7]));const {value}=await import('/module');if(value!==7)throw Error('module');document.querySelector('#result').textContent='EXACT PASS';` : mode === "/error" ? `document.querySelector('#result').textContent='Error: deliberate control';` : ""}</script>`,
      );
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    const base = `http://127.0.0.1:${server.address().port}`;
    try {
      for (const mode of ["success", "error", "timeout", "stale"]) {
        const outputDir = await mkdtemp(
          join(tmpdir(), "browser-completion-test-"),
        );
        const options = {
          chrome,
          url: base + "/" + mode,
          expected: "EXACT PASS",
          pending: "Running…",
          timeoutMs: mode === "timeout" ? 8000 : 15000,
          noSandbox: process.env.TEST_CHROME_NO_SANDBOX === "1",
          outputDir,
        };
        if (mode === "success") {
          const result = await waitForCompletion(options);
          assert(result.html.includes('<p id="result">EXACT PASS</p>'));
          assert.equal(delayed, 1);
        } else
          await assert.rejects(
            waitForCompletion(options),
            mode === "error"
              ? /Document failed/
              : mode === "stale"
                ? /fresh pending/
                : /timeout/,
          );
        const receipt = JSON.parse(
          await readFile(join(outputDir, "result.json"), "utf8"),
        );
        assert.equal(receipt.valid, mode === "success");
        assert(receipt.launchArgs.includes("--disable-background-networking"));
        if (mode === "success") {
          const commands = receipt.protocol.filter((event) => event.id);
          assert.equal(
            commands.filter((event) => event.method === "Target.attachToTarget").length,
            1,
          );
          assert.deepEqual(
            commands.slice(-3).map((event) => event.method),
            ["Runtime.evaluate", "Runtime.evaluate", "Browser.close"],
          );
        }
        assert.equal(receipt.activatePage, false);
        assert(
          !receipt.protocol.some((entry) => entry.method === "Page.bringToFront"),
        );
        assert(receipt.nonce && receipt.url.includes(receipt.nonce));
        if (mode === "timeout") assert.equal(receipt.state.text, "Running…");
      }
    } finally {
      await new Promise((r) => server.close(r));
    }
  },
);

test("page activation requires an explicit boolean", async () => {
  await assert.rejects(
    waitForCompletion({
      chrome: "unused",
      url: "http://localhost/",
      expected: "PASS",
      pending: "WAITING",
      activatePage: "true",
    }),
    /Invalid browser completion configuration/,
  );
});

test(
  "opt-in activation delivers trusted native focusout in a fresh target",
  { skip: !chrome },
  async () => {
    const server = createServer((req, res) => {
      res.setHeader("Content-Type", "text/html; charset=utf-8");
      if (req.url.startsWith("/frame")) {
        res.end('<!doctype html><input id="first"><input id="second">');
        return;
      }
      res.end(`<!doctype html><p id="result">WAITING</p><script type="module">
        const frame = document.createElement('iframe');
        const loaded = new Promise(resolve =>
          frame.addEventListener('load', resolve, {once:true}));
        frame.src='/frame';document.body.append(frame);await loaded;
        const doc=frame.contentDocument;
        const first=doc.querySelector('#first'), second=doc.querySelector('#second');
        let count=0, trusted=false;
        first.addEventListener('focusout', event=>{
          count++;trusted=event.isTrusted;
        });
        first.focus();second.focus();
        if(count!==1 || !trusted || doc.activeElement!==second || !doc.hasFocus())
          throw Error('native focus transition absent');
        document.querySelector('#result').textContent='FOCUS PASS';
      </script>`);
    });
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    const outputDir = await mkdtemp(join(tmpdir(), "browser-focus-test-"));
    try {
      await waitForCompletion({
        chrome,
        url: `http://127.0.0.1:${server.address().port}/`,
        expected: "FOCUS PASS",
        pending: "WAITING",
        activatePage: true,
        outputDir,
        noSandbox: process.env.TEST_CHROME_NO_SANDBOX === "1",
      });
      const report = JSON.parse(
        await readFile(join(outputDir, "result.json"), "utf8"),
      );
      assert.equal(report.activatePage, true);
      const methods = report.protocol.filter((item) => item.id).map((item) => item.method);
      assert.equal(methods.filter((method) => method === "Page.bringToFront").length, 1);
      assert(methods.indexOf("Page.bringToFront") < methods.indexOf("Page.navigate"));
    } finally {
      await new Promise((resolve) => server.close(resolve));
    }
  },
);
