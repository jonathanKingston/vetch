import {createHash} from "node:crypto";
import {once} from "node:events";
import {readFile, realpath} from "node:fs/promises";
import {createServer} from "node:http";
import {extname, join, sep} from "node:path";
import {chromium} from "playwright";

export const sha = data => createHash("sha256").update(data).digest("hex");

const types = {
  ".html": "text/html; charset=utf-8", ".mjs": "text/javascript", ".js": "text/javascript",
  ".css": "text/css", ".svg": "image/svg+xml", ".json": "application/json",
  ".png": "image/png", ".wasm": "application/wasm", ".mts": "text/plain",
};

// A strict static mount. No rewrites, fallback origin, or redirects.
export async function serve(directory, prefix, run, cache = () => "no-store") {
  const root = await realpath(directory);
  const requests = [];
  const server = createServer(async (req, res) => {
    try {
      const {pathname} = new URL(req.url, "http://localhost");
      if (!pathname.startsWith(prefix)) throw Error("outside mount");
      const file = decodeURIComponent(pathname.slice(prefix.length)) +
        (pathname.endsWith("/") ? "index.html" : "");
      const path = await realpath(join(root, file));
      if (!path.startsWith(root + sep)) throw Error("outside bundle");
      const body = await readFile(path);
      const etag = '"' + sha(body) + '"';
      const status = req.headers["if-none-match"] === etag ? 304 : 200;
      requests.push({file, status});
      res.writeHead(status, {
        "Content-Type": types[extname(file)] ?? "application/octet-stream",
        "Cache-Control": cache(file), ETag: etag,
      });
      res.end(status === 304 ? undefined : body);
    } catch {
      requests.push({file: req.url, status: 404});
      res.writeHead(404).end();
    }
  });
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  try {
    await run("http://127.0.0.1:" + server.address().port + prefix, requests);
  } finally {
    server.close();
    server.closeAllConnections();
  }
}

export async function withBrowser(run) {
  const browser = await chromium.launch({args: ["--lang=en-US"]});
  try {
    await run(browser);
  } finally {
    await browser.close();
  }
}
