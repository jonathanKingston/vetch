// Real-time correctness completion for asynchronous documents. No virtual clock.
// Fetch, hashing and dynamic imports may outlive Chromium's virtual-time dump.
// Observing the initial pending text in a fresh document prevents an old/static
// success element from being accepted as completion of this navigation.
// CI pins Node 24.22.1, which provides the built-in WebSocket used for CDP.
import { spawn } from "node:child_process";
import { mkdtemp, readFile, writeFile, mkdir } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { randomUUID } from "node:crypto";
import { pathToFileURL } from "node:url";
const pause = (ms) => new Promise((r) => setTimeout(r, ms));
export class Cdp {
  constructor(socket) {
    this.socket = socket;
    this.next = 0;
    this.pending = new Map();
    this.closed = false;
    this.trace = [];
    socket.addEventListener("message", (event) => {
      const m = JSON.parse(event.data);
      this.trace.push({ response: m.id, method: m.method });
      if (m.id) {
        const p = this.pending.get(m.id);
        if (p) {
          this.pending.delete(m.id);
          m.error
            ? p.reject(Error(JSON.stringify(m.error)))
            : p.resolve(m.result);
        }
      }
    });
    socket.addEventListener("close", () => {
      this.closed = true;
      for (const p of this.pending.values())
        p.reject(Error("CDP closed before completion"));
      this.pending.clear();
    });
  }
  async send(method, params = {}, sessionId) {
    if (this.closed) throw Error("CDP closed");
    const id = ++this.next;
    this.trace.push({ id, method });
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.socket.send(
        JSON.stringify({
          id,
          method,
          params,
          ...(sessionId ? { sessionId } : {}),
        }),
      );
    });
  }
}
export function classifySnapshot(state, { nonce, url, pending, expected }) {
  if (!state || state.nonce !== nonce || state.href !== url) return "waiting";
  if (state.errors.length)
    throw Error("Document exception: " + state.errors.join("\n"));
  if (state.text === expected) {
    if (!state.sawPending)
      throw Error("Success sentinel without fresh pending state");
    if (state.outer !== `<p id="result">${expected}</p>`)
      throw Error("Unexpected success element");
    return "passed";
  }
  // The HTML parser can publish the opening tag before its first text
  // node. A blank status after pending, or after parsing, is still a failure.
  if (
    state.readyState === "loading" &&
    state.sawPending === false &&
    state.text === "" &&
    state.outer === '<p id="result"></p>'
  )
    return "waiting";
  if (state.text !== null && state.text !== pending)
    throw Error("Document failed: " + state.text);
  return "waiting";
}
export async function waitForCompletion({
  chrome,
  url,
  expected,
  pending,
  timeoutMs = 20000,
  noSandbox = false,
  activatePage = false,
  outputDir,
}) {
  if (
    !chrome ||
    !expected ||
    !pending ||
    expected === pending ||
    typeof activatePage !== "boolean" ||
    !Number.isFinite(timeoutMs) ||
    timeoutMs <= 0
  )
    throw Error("Invalid browser completion configuration");
  const root =
    outputDir ?? (await mkdtemp(join(tmpdir(), "browser-completion-")));
  await mkdir(root, { recursive: true });
  const profile = await mkdtemp(join(root, "profile-")),
    nonce = randomUUID(),
    key = "__completion_" + nonce.replaceAll("-", "");
  const target = new URL(url);
  target.searchParams.set("__correctness_run", nonce);
  url = target.href;
  let child,
    cdp,
    sessionId,
    state,
    lastHtml = "",
    valid = false,
    reason;
  let stderr = "";
  const started = Date.now(),
    deadline = started + timeoutMs;
  const bounded = async (promise) => {
    let timer;
    try {
      return await Promise.race([
        promise,
        new Promise((_, reject) => {
          timer = setTimeout(
            () => reject(Error("Browser correctness timeout")),
            Math.max(1, deadline - Date.now()),
          );
        }),
      ]);
    } finally {
      clearTimeout(timer);
    }
  };
  try {
    child = spawn(
      chrome,
      [
        "--headless",
        "--disable-gpu",
        // Suppress Chrome's own startup requests. Page fetches still use real I/O.
        "--disable-background-networking",
        "--no-first-run",
        "--no-default-browser-check",
        "--remote-debugging-address=127.0.0.1",
        "--remote-debugging-port=0",
        `--user-data-dir=${profile}`,
        ...(noSandbox ? ["--no-sandbox"] : []),
        "about:blank",
      ],
      { detached: true, stdio: ["ignore", "ignore", "pipe"] },
    );
    let spawnError;
    child.on("error", (e) => {
      spawnError = e;
    });
    child.stderr.setEncoding("utf8");
    child.stderr.on("data", (s) => {
      stderr += s;
    });
    let port, path;
    while (Date.now() < deadline) {
      if (spawnError) throw spawnError;
      if (child.exitCode !== null || child.signalCode)
        throw Error("Chrome exited before completion");
      try {
        [port, path] = (
          await readFile(join(profile, "DevToolsActivePort"), "utf8")
        )
          .trim()
          .split("\n");
        // Chrome creates DevToolsActivePort before writing its two lines.
        if (port && path) break;
      } catch {}
      await pause(25);
    }
    if (!port || !path) throw Error("Browser correctness timeout starting CDP");
    const ws = new WebSocket(`ws://127.0.0.1:${port}${path}`);
    await bounded(
      new Promise((resolve, reject) => {
        ws.addEventListener("open", resolve, { once: true });
        ws.addEventListener("error", reject, { once: true });
      }),
    );
    cdp = new Cdp(ws);
    const { targetId } = await bounded(
      cdp.send("Target.createTarget", { url: "about:blank" }),
    );
    ({ sessionId } = await bounded(
      cdp.send("Target.attachToTarget", { targetId, flatten: true }),
    ));
    const send = (method, params) =>
      bounded(cdp.send(method, params, sessionId));
    await send("Page.enable");
    await send("Runtime.enable");
    await send("Network.enable");
    await send("Network.setCacheDisabled", { cacheDisabled: true });
    await send("Page.addScriptToEvaluateOnNewDocument", {
      source: `(() => {
    let sawPending = false;
    const errors = [];
    const observe = () => {
      if (document.querySelector('#result')?.textContent === ${JSON.stringify(pending)}) {
        sawPending = true;
      }
    };
    new MutationObserver(observe).observe(document, {
      subtree: true, childList: true, characterData: true
    });
    addEventListener('error', e => errors.push(e.message));
    addEventListener('unhandledrejection', e => errors.push(String(e.reason)));
    Object.defineProperty(window, ${JSON.stringify(key)}, {
      value: () => {
        observe();
        const p = document.querySelector('#result');
        return {
          nonce: ${JSON.stringify(nonce)}, href: location.href, sawPending, errors,
          readyState: document.readyState, text: p?.textContent ?? null, outer: p?.outerHTML ?? null
        };
      }
    });
  })()`,
    });
    // Opt-in for focus-dependent correctness documents: a newly created CDP
    // target may be backgrounded while activeElement still changes. Activate
    // normally; do not synthesize DOM focus/blur events or emulate focus.
    if (activatePage) await send("Page.bringToFront");
    const navigation = await send("Page.navigate", { url });
    if (navigation.errorText)
      throw Error("Navigation failed: " + navigation.errorText);
    while (Date.now() < deadline) {
      const result = await send("Runtime.evaluate", {
        expression: `window[${JSON.stringify(key)}]?.()`,
        returnByValue: true,
      });
      if (result.exceptionDetails)
        throw Error(
          "Completion evaluation failed: " +
            JSON.stringify(result.exceptionDetails),
        );
      state = result.result.value;
      const verdict = classifySnapshot(state, {
        nonce,
        url,
        pending,
        expected,
      });
      if (verdict === "passed") {
        valid = true;
        break;
      }
      await pause(25);
    }
    if (!valid)
      throw Error(
        "Browser correctness timeout waiting for exact success sentinel",
      );
  } catch (error) {
    reason = String(error);
  } finally {
    if (cdp && !cdp.closed) {
      if (sessionId) {
        try {
          // Check the final DOM independently on the same page. Only failure
          // diagnostics get a separate short grace period after the deadline.
          const request = cdp.send(
            "Runtime.evaluate",
            {
              expression: `location.href === ${JSON.stringify(url)} ? document.documentElement.outerHTML : ""`,
              returnByValue: true,
            },
            sessionId,
          );
          const snapshot = valid
            ? await bounded(request)
            : await Promise.race([request, pause(300)]);
          lastHtml = snapshot?.result?.value ?? "";
        } catch (error) {
          reason ??= String(error);
        }
      }
      try {
        cdp.send("Browser.close").catch(() => {});
      } catch {}
      cdp.socket.close();
    }
    if (child?.pid) {
      await Promise.race([
        new Promise((r) => {
          if (child.exitCode !== null || child.signalCode) r();
          else child.once("exit", r);
        }),
        pause(500),
      ]);
      try {
        process.kill(-child.pid, "SIGKILL");
      } catch (e) {
        if (e.code !== "ESRCH") reason ??= String(e);
      }
    }
    if (valid && !lastHtml.includes(`<p id="result">${expected}</p>`)) {
      valid = false;
      reason ??= "Final DOM snapshot missing exact success element";
    }
    await writeFile(join(root, "page.html"), lastHtml);
    await writeFile(join(root, "chrome.stderr"), stderr);
    await writeFile(
      join(root, "result.json"),
      JSON.stringify(
        {
          valid,
          reason,
          nonce,
          url,
          expected,
          pending,
          activatePage,
          state,
          profile,
          chrome,
          launchArgs: child?.spawnargs,
          html: "page.html",
          stderr: "chrome.stderr",
          protocol: cdp?.trace,
        },
        null,
        2,
      ) + "\n",
    );
  }
  if (!valid || reason)
    throw Error(`${reason ?? "Browser did not complete"}; evidence: ${root}`);
  return { html: lastHtml, evidence: root };
}
if (
  process.argv[1] &&
  import.meta.url === pathToFileURL(resolve(process.argv[1])).href
) {
  const [chrome, url, expected, pending, outputDir, ...flags] =
    process.argv.slice(2);
  try {
    const result = await waitForCompletion({
      chrome,
      url,
      expected,
      pending,
      outputDir,
      noSandbox: flags.includes("--no-sandbox"),
      activatePage: flags.includes("--activate-page"),
    });
    process.stdout.write(result.html + "\n");
  } catch (e) {
    console.error(String(e));
    process.exitCode = 1;
  }
}
