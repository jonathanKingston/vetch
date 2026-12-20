// Order in each four-way comparison: emitted JS, direct Wasm, JS VM, Wasm VM.
// Paths are relative to the demo, except for the top-level dist/ outputs.
function four(emitted, wasm, program, interpreter = "interpreter.wasm",
              js = "js-vm.mjs", vm = "wasm-vm.mjs") {
  return [emitted, wasm, js + " " + program, vm + " " + program + " " + interpreter];
}

function modes(control, param, assets, names = ["js", "wasm", "js-vm", "wasm-vm"]) {
  return {control, param, engines: Object.fromEntries(names.map((name, i) => [name, assets[i]]))};
}

const todo = {
  engines: {js: "dist/todo-app.mjs", wasm: "dist/todo-wasm-app.mjs dist/todo-rust.wasm"},
  unavailable: ["Bytecode + JS VM", "Bytecode + Wasm VM"],
};

export const guitarTake = "sequencer/guitar/take.html";
export const stream = "streaming-markdown/";
export const demos = {
  [stream]: {engines: {css: "capture.css"}, hostOnly: true},
  "lean/": {engines: {proof: "proof.mjs proofs.json"}, hostOnly: true},
  "lean/primes/": {engines: {capture: "primes.css"}, hostOnly: true},
  "city-traffic/": {engines: {wasm: "traffic.wasm"}, directOnly: /both bytecode builds are not available/i},
  [guitarTake]: {engines: {webAudio: "sequencer/guitar/take.mjs"}, hostOnly: true},
  "browser/": {...modes("#counter-mode", "mode",
    four("dist/counter.mjs", "counter.wasm", "counter.bin", "counter-interpreter.wasm",
      "counter-js-vm.mjs", "counter-wasm-vm.mjs")), implicit: "js"},
  "browser/todo/": todo,
  "browser/todo-wasm/": {...todo, initial: "wasm"},
  "scanner/": {...modes("#scanner-mode", "mode",
    four("dist/scanner.mjs", "scanner.wasm", "scanner-kernel.bin", "scanner-vm.wasm",
      "scanner-js-vm.mjs", "scanner-wasm-vm.mjs")), implicit: "js"},
  "bytecode/": {...modes("input[name=mode]:checked", "mode",
    four("direct-generated.mjs", "direct.wasm", "0.bin", "w.wasm", "js.mjs", "wasm.mjs"),
    ["generated", "direct", "js", "wasm"]), initial: "all"},
  "ci-explorer/": modes("#mode", "mode",
    four("kernel-js.mjs", "report-kernel.wasm", "ci-explorer.bin", "interpreter.wasm",
      "js-interpreter.mjs", "wasm-interpreter.mjs")),
  "ci-explorer/report-model/": {
    engines: {wasm: "model.wasm"}, single: true,
    unavailable: ["Emitted JS", ...todo.unavailable],
  },
  "life/": {...modes("#mode", "mode", four("emitted.mjs", "life.wasm", "life.bin")), implicit: "js"},
  "commonmark-lab/": modes("#backend", "mode",
    [...four("emitted.mjs", "direct.mjs direct.wasm", "engine.bin", "vm.wasm")
      .map(files => files + " entities.bin"), "commonmark.mjs", "cmark.mjs cmark.wasm"],
    ["emitted", "direct", "js-vm", "wasm-vm", "commonmark", "cmark"]),
  "csv/": modes("#engine", "backend",
    [...four("emitted.mjs", "direct.mjs direct.wasm", "csv.bin", "vm.wasm",
      "jsvm.mjs", "wasmvm.mjs"), "papa.mjs"].map(files => files.split(" ")
        .map(file => "assets/" + file).join(" ")),
    ["emitted", "direct", "jsvm", "wasmvm", "papa"]),
  "dither/": modes("#engine", "engine", four("emitted.mjs", "dither.wasm", "dither.bin")),
  "spatial/": modes("#engine", "engine",
    [...four("emitted.mjs", "brush.wasm", "brush.bin"), "handwritten.mjs", "kdbush.mjs"],
    ["js", "wasm", "js-vm", "wasm-vm", "handwritten", "kdbush"]),
  "island-routes/": {engines: {wasm: "route.wasm"}, directOnly: /bytecode are not built/i},
  "particles/": {...modes("#engine", "engine",
    [...four("unsigned.mjs", "particles.wasm", "particle.bin", "interpreter.wasm",
      "jsvm.mjs", "wasmvm.mjs"), "reference.mjs"],
    ["emitted", "wasm", "js-vm", "wasm-vm", "js"]),
    initial: "wasm", ui: "ui.wasm", single: true,
    values: {wasm: "0", js: "1", emitted: "2", "js-vm": "3", "wasm-vm": "4"}},
  "sound/": {...modes("#engine", "engine", ["filter64.mjs", "filter64.wasm"], ["emitted", "wasm"]),
    single: true, unavailable: todo.unavailable},
  "sound/fixed/": {...modes("#engine", "mode",
    four("emitted.mjs", "fixed.wasm", "fixed-vm.bin", "interpreter.wasm", "jsvm.mjs", "wasmvm.mjs")),
    initial: "wasm", single: true},
  "glitch/": {...modes("#engine", "mode", four("emitted.mjs", "glitch.wasm", "glitch.bin",
    "sequencer/clock/interpreter.wasm", "sequencer/clock/jsvm.mjs", "sequencer/clock/wasmvm.mjs")),
    initial: "wasm", selectorOnly: true},
  "music/": {engines: {webAudio: "music.mjs"}, hostOnly: true},
  "sequencer/": {...modes("#clock", "clock",
    four("clock/emitted.mjs", "clock/clock.wasm", "clock/clock.bin", "clock/interpreter.wasm",
      "clock/jsvm.mjs", "clock/wasmvm.mjs"), ["emitted", "wasm", "js-vm", "wasm-vm"]),
    single: true},
  "pinboard/": {engines: {wasm: "physics.wasm"}, directOnly: /No emitted-JS or bytecode build/i},
};

export const sizeIndex = ["browser/", "scanner/", "bytecode/", "browser/todo/", "ci-explorer/",
  "ci-explorer/report-model/", "life/", "commonmark-lab/", "csv/", "dither/", "spatial/"];

// Check labels independently of href. A permutation of two working links must fail.
const labels = [
  /^(Emitted JS|Emitted JavaScript|Direct generated JS)/i,
  /^Direct (Rust|Wasm)/i,
  /^(Bytecode|Shared|Binary|CM01).*\b(JS|JavaScript)\b/i,
  /^(Bytecode|Shared|Binary|CM01).*\b(Wasm|WebAssembly)\b/i,
];
const references = {commonmark: /^commonmark\.js/i, cmark: /^cmark/i, papa: /^Papa Parse/i,
  handwritten: /^Handwritten/i, kdbush: /^KDBush/i, js: /^Handwritten/i};

export function builds(route) {
  const demo = demos[route];
  if (demo.directOnly || demo.hostOnly || demo.selectorOnly) return [];
  return Object.keys(demo.engines).flatMap((mode, i) => {
    const index = demo.control || route.startsWith("browser/todo") ? i : 1;
    const label = labels[index] ?? references[mode];
    const target = demo.param ? route + (mode === demo.implicit ? "" : "?" + demo.param + "=" + mode)
      : route.startsWith("browser/todo") ? (mode === "js" ? "browser/todo/" : "browser/todo-wasm/") : route;
    return Array(demo.single || i >= 4 ? 1 : 2).fill({target, label, mode});
  });
}

// These are browser observations, never a release qualification. The shared
// bytecode comparison is experimental. References cannot fill compiler slots.
export const lanes = ["emitted JS", "direct Wasm", "bytecode + JS VM", "bytecode + Wasm VM"];
export function reportMatrix(covered) {
  const rows = [];
  for (const [route, demo] of Object.entries(demos)) {
    if (demo.hostOnly) continue;
    const keys = Object.keys(demo.engines);
    const row = {route};
    for (const [i, lane] of lanes.entries()) {
      const key = keys.length === 1 ? (i === 1 ? keys[0] : undefined) : keys[i];
      const experimental = i >= 2 || ["commonmark-lab/", "csv/"].includes(route)
        || (route === "bytecode/" && i === 0);
      // TodoMVC's two rows link to independent HTML entry points.
      const entry = route.startsWith("browser/todo")
        ? (key === "js" ? "browser/todo/" : "browser/todo-wasm/") : route;
      row[lane] = !key ? "Not built" : !covered.has(entry + ":" + key) ? "Unverified"
        : experimental ? "Experimental" : "Exercised";
    }
    rows.push(row);
  }
  console.table(rows);
  const gaps = rows.filter(row => lanes.some(lane => row[lane] !== "Exercised"));
  console.log("Missing production parity (experimental, unavailable or unverified):",
    gaps.map(row => row.route).join(", "));
  return {
    gaps: gaps.length,
    unverified: rows.filter(row => lanes.some(lane => row[lane] === "Unverified")),
  };
}

export function assetPath(route, file) {
  return file.startsWith("dist/") || file.startsWith("sequencer/") ? file : route + file;
}
