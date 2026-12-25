import {guitarTake, stream} from "./inventory.mjs";
import {readFile} from "node:fs/promises";
import assert from "node:assert/strict";

async function shows(page, selector, hasText) {
  await page.locator(selector).filter({hasText}).waitFor();
}

export async function count(page) {
  await shows(page, "#count", /^0$/);
  await page.click("#increment");
  await shows(page, "#count", /^1$/);
  await page.click("#decrement");
  await shows(page, "#count", /^0$/);
}

async function download(page, selector) {
  const [file] = await Promise.all([page.waitForEvent("download"), page.click(selector)]);
  return readFile(await file.path());
}

async function printImage(page, glitch) {
  const field = glitch ? "#upload" : "#photo";
  const canvas = glitch ? "#art" : "#after";
  const image = await page.evaluate(() => {
    const c = document.createElement("canvas");
    c.width = 192;
    c.height = 96;
    const ctx = c.getContext("2d");
    const gradient = ctx.createLinearGradient(0, 0, 180, 95);
    gradient.addColorStop(0, "darkgreen");
    gradient.addColorStop(1, "yellow");
    ctx.fillStyle = gradient;
    ctx.fillRect(0, 0, c.width, c.height);
    return c.toDataURL().split(",")[1];
  });
  await page.setInputFiles(field, {
    name: "gradient.png", mimeType: "image/png", buffer: Buffer.from(image, "base64"),
  });
  await page.waitForFunction(id => document.querySelector(id).width === 192, canvas);
  const pixels = () => page.locator(canvas).evaluate(c => c.toDataURL().split(",")[1]);
  const output = await pixels();
  assert.ok(output !== image, "Image unchanged");
  const png = await download(page, "#save");
  assert.equal(png.subarray(1, 4).toString(), "PNG");
  assert.equal(png.readUInt32BE(16), 192);
  assert.equal(png.readUInt32BE(20), 96);
  assert.ok(png.toString("base64") === output, "Saved image differs from canvas");
  await page.setInputFiles(field, {name: "bad.png", mimeType: "image/png", buffer: Buffer.from("bad")});
  await shows(page, "#status", /decod/i);
  assert.ok(await pixels() === output, "Invalid image replaced the last good render");
  return png;
}

// Return deterministic outputs for comparison between engines at the same viewport.
export async function interact(page, route, mode) {
  switch (route) {
    case "browser/":
      return count(page);
    case "browser/todo/":
    case "browser/todo-wasm/":
      await page.fill(".new-todo", "Smoke task");
      await page.press(".new-todo", "Enter");
      return shows(page, ".todo-list li", "Smoke task");
    case "scanner/":
      await page.fill("#source", "# Smoke");
      await page.click("form button");
      return shows(page, "#result", /^1 heading marker · 7 UTF-8 bytes$/);
    case "bytecode/":
      await page.fill("#value", "12.34");
      await page.click("form button");
      for (const path of mode === "all" ? ["generated", "direct", "js", "wasm"] : [mode]) {
        await shows(page, "#" + path, /^1234 cents$/);
      }
      return;
    case "ci-explorer/":
    case "ci-explorer/report-model/":
      await shows(page, "#shown", /of [1-9]/);
      await page.fill("#filter", "no-such-group-42997");
      return shows(page, "#shown", "Showing 0 of 0");
    case "life/": {
      await shows(page, "#status", /ready/i);
      await page.selectOption("#pattern", "blinker");
      const board = () => page.locator("#board").evaluate(c => c.toDataURL());
      const before = await board();
      await page.click("#step");
      await shows(page, "#generation", /^1$/);
      const after = await board();
      assert.ok(before !== after, "Blinker did not move");
      await page.click("#step");
      await shows(page, "#population", /^3$/);
      assert.ok(before === await board(), "Blinker did not return");
      return after;
    }
    case "commonmark-lab/":
      await shows(page, "#status", "Exact match");
      await page.fill("#input", "# Café & tea\n\n- **One**\n- Two");
      await shows(page, "#html", "<strong>One</strong>");
      await shows(page, "#html", "<h1>Café &amp; tea</h1>");
      return page.textContent("#html");
    case "csv/": {
      await shows(page, "#range", / of /);
      await page.setInputFiles("#file", {
        name: "smoke.csv", mimeType: "text/csv",
        buffer: Buffer.from('name,note,number\r\nZoë,"Perú, 東京",42\r\nA,"a ""quote""",7'),
      });
      await shows(page, "#table td", /^Zoë$/);
      const cells = await page.locator("#table td").allTextContents();
      assert.deepEqual(cells, ["2", "Zoë", "Perú, 東京", "42", "3", "A", 'a "quote"', "7"]);
      return JSON.stringify(cells);
    }
    case "dither/":
      await shows(page, "#status", "Printed");
      return printImage(page, false);
    case "spatial/":
      await shows(page, "#status", "points selected");
      await page.selectOption("#size", "128");
      await shows(page, "#status", "of 128 points selected");
      return page.locator("#cloud").evaluate(c => c.toDataURL());
    case "island-routes/": {
      await shows(page, "#status", "steps");
      const before = await page.textContent("#status");
      await page.click("#next");
      await shows(page, "#status", "steps");
      assert.notEqual(await page.textContent("#status"), before);
      return;
    }
    case "particles/":
      await shows(page, "#status", "4,096 points");
      await page.getByRole("button", {name: "Resume"}).click();
      await page.getByRole("button", {name: "Pause"}).click();
      return shows(page, "#play", "Resume");
    case "sound/":
    case "sound/fixed/": {
      await page.waitForSelector("#play:enabled");
      const before = await page.getAttribute("#wet", "d");
      assert.ok(before);
      await page.press("#cutoff", "Home");
      await page.waitForFunction(old => {
        const path = document.querySelector("#wet").getAttribute("d");
        return path && path !== old;
      }, before);
      const trace = await page.getAttribute("#wet", "d");
      await page.click("#play");
      await shows(page, "#play", "Stop");
      await page.click("#play");
      await shows(page, "#play", "Play");
      return trace;
    }
    case "glitch/": {
      await page.waitForSelector("#save:enabled");
      const before = await page.locator("#art").evaluate(canvas => canvas.toDataURL());
      await page.click('[data-preset="chroma"]');
      await page.waitForFunction(old => document.querySelector("#art").toDataURL() !== old, before);
      return printImage(page, true);
    }
    case "music/": {
      // A 100 ms mono PCM fixture, generated without any recording or download.
      const wav = Buffer.alloc(44 + 1600);
      wav.write("RIFF", 0);
      wav.writeUInt32LE(wav.length - 8, 4);
      wav.write("WAVEfmt ", 8);
      wav.writeUInt32LE(16, 16);
      wav.writeUInt16LE(1, 20);
      wav.writeUInt16LE(1, 22);
      wav.writeUInt32LE(8000, 24);
      wav.writeUInt32LE(16000, 28);
      wav.writeUInt16LE(2, 32);
      wav.writeUInt16LE(16, 34);
      wav.write("data", 36);
      wav.writeUInt32LE(wav.length - 44, 40);
      for (let i = 0; i < 800; i++) wav.writeInt16LE(8000 * Math.sin(i / 4), 44 + 2 * i);
      await page.setInputFiles("#files", {name: "tone.wav", mimeType: "audio/wav", buffer: wav});
      await shows(page, "#status", "1 track added");
      await page.press("[data-gain]", "Home");
      await shows(page, "#tracks output", "-36 dB");
      const mix = await download(page, "#export");
      assert.equal(mix.subarray(0, 4).toString(), "RIFF");
      assert.equal(mix.subarray(8, 12).toString(), "WAVE");
      assert.equal(mix.readUInt32LE(40), mix.length - 44);
      assert.ok(mix.subarray(44).some(sample => sample !== 0));
      await page.check("[data-mute]");
      const muted = await download(page, "#export");
      assert.equal(muted.length, mix.length);
      assert.ok(muted.subarray(44).every(sample => sample === 0));
      await page.setInputFiles("#files", {name: "bad.wav", mimeType: "audio/wav", buffer: Buffer.from("bad")});
      return shows(page, "#status", "Could not open");
    }
    case "lean/":
      await shows(page, "#position", /^1 of /);
      await page.click("#next");
      return shows(page, "#position", /^2 of /);
    case "lean/primes/": {
      // A recorded proof: each step is a closed disclosure until opened.
      const step = page.locator("details").nth(1);
      assert.equal(await step.getAttribute("open"), null);
      await step.locator(":scope > summary").click();
      await page.waitForFunction(() => document.querySelectorAll("details")[1].open);
      return;
    }
    case "city-traffic/":
      await shows(page, "#tick", /^0$/);
      await page.click("#step");
      return shows(page, "#tick", /^1$/);
    case stream:
      await page.locator('label[for="step-2"]').click();
      await page.waitForSelector("#step-2:checked", {state: "attached"});
      await page.waitForSelector("#frame-2");
      return;
    case guitarTake: {
      const response = page.waitForResponse(r => r.url() === new URL("live-take.wav", page.url()).href && r.ok());
      await page.locator("#play").click();
      const wav = await (await response).body();
      assert.equal(wav.subarray(0, 4).toString(), "RIFF");
      assert.equal(wav.subarray(8, 12).toString(), "WAVE");
      await page.waitForFunction(() => Number.parseFloat(document.querySelector("#position").value) > 0.10);
      await page.locator("#dry").click();
      assert.equal(await page.locator("#dry").getAttribute("aria-pressed"), "true");
      const position = Number.parseFloat(await page.locator("#position").evaluate(node => node.value));
      await page.waitForFunction(prev => Number.parseFloat(document.querySelector("#position").value) > prev + 0.10, position);
      await page.locator("#dry").click();
      assert.equal(await page.locator("#dry").getAttribute("aria-pressed"), "false");
      await page.getByRole("button", {name: "Pause", exact: true}).click();
      assert.equal(await page.getByRole("button", {name: "Play", exact: true}).count(), 1);
      return;
    }
    case "sequencer/":
      await page.click("#play");
      await shows(page, "#play", "Stop");
      await shows(page, "#position", /^0[2-9] \/ 16$/);
      await page.click("#play");
      return shows(page, "#play", "Play");
    case "pinboard/":
      await page.click("#drop");
      return shows(page, "#status", "12 balls");
    default:
      throw Error("No interaction for " + route);
  }
}
