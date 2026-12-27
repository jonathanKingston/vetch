import { readFile, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

// Prepare the private header's Node oracle from the same generated module
// used by the full renderer test. Only this scratch copy redirects DOM calls.
const [legacyPath, outputPath] = process.argv.slice(2);
if (!legacyPath || !outputPath || resolve(legacyPath) === resolve(outputPath)) {
  throw new Error("Expected distinct generated legacy and scratch output paths");
}
const legacy = await readFile(legacyPath, "utf8");
const bindings = new Set(
  Array.from(legacy.matchAll(/^import \{ (\w+) as \$host\d+ \} from "\.\/dom-checked\.mjs";$/gm), match => match[1]),
);
if (bindings.size === 0 || !legacy.includes("function $f_render(")) {
  throw new Error("Generated TodoMVC reference lacks its render function or DOM imports");
}
const hostSource = Array.from(bindings, name =>
  `export function ${name}(...args) { return globalThis.probe(${JSON.stringify(name)}, ...args); }`
).join("\n");
const hostUrl = "data:text/javascript;base64," + Buffer.from(hostSource).toString("base64");
const reference = pathToFileURL(resolve(legacyPath));
const scoped = legacy.replace(/from "(\.\/[^"]+)"/g, (_, path) =>
  "from " + JSON.stringify(path === "./dom-checked.mjs" ? hostUrl : new URL(path, reference).href)
);
await writeFile(outputPath, scoped + "\nexport { $f_render as scopedRender };\n", { flag: "wx" });
