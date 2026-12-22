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
    case "life/":
      await shows(page, "#status", /ready/i);
      await page.click("#step");
      return shows(page, "#generation", /^1$/);
    case "commonmark-lab/":
      await shows(page, "#status", "Exact match");
      await page.fill("#input", "# Smoke");
      return shows(page, "#html", "<h1>Smoke</h1>");
    case "csv/":
      await shows(page, "#range", / of /);
      await page.setInputFiles("#file", {
        name: "smoke.csv", mimeType: "text/csv", buffer: Buffer.from("name,value\nSmoke,42"),
      });
      return shows(page, "#table td", /^Smoke$/);
    case "dither/": {
      await shows(page, "#status", "Printed");
      const image = await page.evaluate(() => document.createElement("canvas").toDataURL().split(",")[1]);
      await page.setInputFiles("#photo", {
        name: "smoke.png", mimeType: "image/png", buffer: Buffer.from(image, "base64"),
      });
      return shows(page, "#status", "Printed 300 × 150 pixels");
    }
    case "spatial/":
      await shows(page, "#status", "points selected");
      await page.selectOption("#size", "128");
      return shows(page, "#status", "of 128 points selected");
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
      return;
    }
    case "glitch/": {
      await page.waitForSelector("#save:enabled");
      const before = await page.locator("#art").evaluate(canvas => canvas.toDataURL());
      await page.click('[data-preset="chroma"]');
      await page.waitForFunction(old => document.querySelector("#art").toDataURL() !== old, before);
      return;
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
      return shows(page, "#tracks output", "-36 dB");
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
