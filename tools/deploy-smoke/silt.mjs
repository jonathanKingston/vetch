// SPDX-License-Identifier: AGPL-3.0-or-later
// Opt-in test only. The four staged files contain neither this driver nor the native mock.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  copyFileSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { chromium, webkit } from "playwright";

const src = resolve(import.meta.dirname, "../../examples/silt-playable");
const actions = "wsadeRfm";
const buttons = ["forward", "back", "left", "right", "tune", "restart", "repair", "map-toggle"];
const back = (n) => "s".repeat(n);
const route = [
  "-fmadwwwwwwefem", // Miss repair, open map, turn both ways, repair and tune North.
  back(15),
  "aaa",
  back(3),
  "a",
  back(10),
  "dd",
  back(5),
  "efe", // Central
  back(6),
  "d",
  back(13),
  "aaasassassa",
  back(10),
  "aaa",
  back(14),
  "efe", // East
  "a",
  back(6),
  "a",
  back(34),
  "ewmR", // Exit, try walking after escape, open map and restart.
].join("");
const mime = {
  "index.html": "text/html",
  "style.css": "text/css",
  "stage-core.mjs": "text/javascript",
  "stage-host.mjs": "text/javascript",
};

function native(dir) {
  copyFileSync(join(import.meta.dirname, "silt-native.rs"), join(dir, "imports.rs"));
  copyFileSync(join(src, "scene.rs"), join(dir, "scene.rs"));
  writeFileSync(
    join(dir, "demo.rs"),
    readFileSync(join(src, "demo.rs"), "utf8") + "\nfn main() { imports::play(); }\n",
  );
  const oracle = join(dir, "oracle");
  execFileSync("rustc", [
    "--edition=2024",
    "-C",
    "overflow-checks=on",
    join(dir, "demo.rs"),
    "-o",
    oracle,
  ]);
  const digits = [...route].map((a) => (a === "-" ? "-" : actions.indexOf(a))).join("");
  const rows = execFileSync(oracle, [digits], { encoding: "utf8" })
    .trimEnd()
    .split("\n")
    .map((row) => {
      const [x, y, heading, tuned, repaired, done, map, engaged, fills, ...message] =
        row.split(" ");
      return {
        pose: [+x, +y, +heading],
        tuned: +tuned,
        repaired: +repaired,
        done: done === "true",
        map: map === "true",
        engaged: engaged === "true",
        fills: +fills,
        status: message.join(" "),
      };
    });
  assert.equal(rows.length, route.length);
  assert.deepEqual(
    rows.filter((r) => r.engaged).map((r) => r.repaired),
    [1, 3, 7],
  );
  assert.deepEqual([...new Set(rows.map((r) => r.tuned))], [0, 1, 3, 7]);
  assert.equal(rows[1].engaged, false);
  assert.match(rows[1].status, /Move closer/);
  assert.equal(rows.at(-4).done, true);
  assert.deepEqual(rows.at(-3).pose, rows.at(-4).pose);
  assert.equal(rows.at(-2).map, true);
  assert.deepEqual(rows.at(-1), rows[0]);
  return rows;
}

async function sample() {
  const m = await import("./stage-host.mjs");
  const h = m.binding_current_state();
  const fills = window.fills;
  window.fills = 0;
  const pixel = (x, y) =>
    Array.from(
      document.querySelector("canvas").getContext("2d").getImageData(x, y, 1, 1).data,
    ).slice(0, 3);
  return {
    pose: [m.binding_player_x(h), m.binding_player_y(h), m.binding_heading(h)],
    tuned: m.binding_relay_mask(h),
    repaired: m.binding_repaired_mask(h),
    done: m.binding_is_done(h),
    status: document.querySelector("#status").textContent,
    map: document.querySelector("#map-toggle").getAttribute("aria-pressed") === "true",
    engaged: document.querySelector("#tool").classList.contains("engaged"),
    fills,
    north: pixel(467, 40),
    inputs: window.inputs,
    last: window.last,
    wasm: window.wasm,
    collar: getComputedStyle(document.querySelector("#tool .band")).fill,
  };
}

async function play(browser, mobile, site, expected) {
  const base = "http://127.0.0.1:41417/" + (mobile ? "vetch/" : "") + "silt-playable/";
  const context = await browser.newContext({
    hasTouch: mobile,
    isMobile: mobile,
    viewport: mobile ? { width: 390, height: 844 } : { width: 1100, height: 830 },
    reducedMotion: "reduce",
    serviceWorkers: "block",
  });
  try {
    const errors = [],
      seen = [];
    const allowed = new Map(
      Object.keys(mime).map((file) => [base + (file === "index.html" ? "" : file), file]),
    );
    await context.route("**/*", (route) => {
      const request = route.request();
      const file = allowed.get(request.url());
      if (!file || request.method() !== "GET") {
        errors.push(request.url());
        return route.abort();
      }
      seen.push(file);
      return route.fulfill({ path: join(site, file), contentType: mime[file] });
    });
    await context.routeWebSocket("**/*", (socket) => {
      errors.push(socket.url());
      socket.close();
    });
    await context.addInitScript((mobile) => {
      window.inputs = window.fills = window.wasm = 0;
      addEventListener(
        mobile ? "touchstart" : "keydown",
        (e) => {
          if (e.isTrusted) window.inputs++;
        },
        true,
      );
      const draw = CanvasRenderingContext2D.prototype.fillRect;
      CanvasRenderingContext2D.prototype.fillRect = function (...args) {
        window.fills++;
        window.last = args;
        return draw.apply(this, args);
      };
      for (const name of [
        "compile",
        "compileStreaming",
        "instantiate",
        "instantiateStreaming",
        "Module",
      ]) {
        WebAssembly[name] = function () {
          window.wasm++;
          throw new Error("unexpected Wasm " + name);
        };
      }
    }, mobile);
    const page = await context.newPage();
    page.on("pageerror", (e) => errors.push(e.message));
    page.setDefaultTimeout(10000);
    await page.goto(base);
    await context.setOffline(true);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    for (const [i, input] of [...route].entries()) {
      if (mobile && i) await page.locator("#" + buttons[actions.indexOf(input)]).tap();
      else if (input === "R") await page.locator("#restart").press("Enter");
      else if (i) await page.keyboard.press(input);
      const { pose, north, inputs, last, wasm, collar, ...state } = await page.evaluate(sample);
      const { pose: target, ...wanted } = expected[i];
      const label = [base, i, input].join(" ");
      assert.equal(inputs, i, label);
      assert.equal(wasm, 0, label);
      assert.equal(collar, wanted.engaged ? "rgb(156, 242, 179)" : "rgb(211, 155, 94)", label);
      assert.deepEqual(state, wanted, label);
      pose.forEach((v, k) => assert.ok(Math.abs(v - target[k]) < 1e-10, label));
      if (state.map) {
        // The final dot of the compass should follow the actual pose.
        const [x, y, angle] = target;
        const [u, v] = last;
        assert.ok(Math.abs(u + 1 - (440 + 11 * x + 10 * Math.cos(angle))) < 0.0001, label);
        assert.ok(Math.abs(v + 1 - (13 + 11 * y + 10 * Math.sin(angle))) < 0.0001, label);
      }
      if (state.map && !state.done) {
        assert.deepEqual(
          north,
          state.tuned ? [156, 242, 179] : state.repaired ? [255, 203, 120] : [68, 44, 48],
          label,
        );
      }
      assert.deepEqual(errors, []);
    }
    assert.deepEqual(seen.sort(), Object.keys(mime).sort());
    console.log(
      browser.browserType().name(),
      browser.version(),
      mobile ? "touch" : "keyboard",
      route.length - 1,
      "inputs, three tuned relays, escape and restart",
    );
  } finally {
    await context.close();
  }
}

const dir = mkdtempSync(join(tmpdir(), "silt-smoke-"));
try {
  const site = join(dir, "site");
  execFileSync("sh", [join(src, "build.sh"), site], { stdio: "inherit" });
  assert.deepEqual(readdirSync(site).sort(), Object.keys(mime).sort());
  const expected = native(dir);
  for (const type of [chromium, webkit]) {
    const browser = await type.launch({ headless: true });
    try {
      for (const mobile of [false, true]) await play(browser, mobile, site, expected);
    } finally {
      await browser.close();
    }
  }
} finally {
  rmSync(dir, { recursive: true, force: true });
}
