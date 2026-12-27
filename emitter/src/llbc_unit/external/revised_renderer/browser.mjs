import assert from "node:assert/strict";
import {spawn} from "node:child_process";
import {readFileSync,mkdirSync} from "node:fs";
import {createServer} from "node:http";
import {join,resolve} from "node:path";
import {once} from "node:events";

const [dist, modulePath, chrome, profile] = process.argv.slice(2,6).map(p => resolve(p));
mkdirSync(profile);
const files = new Map([
    ["/", '<!doctype html><meta charset=utf-8><div id=app></div><script type=module src="/page.mjs"></script>'],
    ["/page.mjs", readFileSync(new URL("./page.mjs", import.meta.url))],
    ["/render.mjs", readFileSync(modulePath)],
    ["/reference.mjs", readFileSync(join(dist,"todo-dom.mjs"),"utf8") +
        "\nexport { $f_install as install, $f_render as render };\n"],
]);
for (const name of ["scalar.mjs","dom-checked.mjs","dom-idl.mjs"]) {
    files.set("/"+name,readFileSync(join(dist,name)));
}
const server = createServer((req,res) => {
    if (!files.has(req.url)) return res.writeHead(404).end();
    res.setHeader("Content-Type", req.url === "/" ? "text/html" : "text/javascript");
    res.end(files.get(req.url));
});
server.listen(0,"127.0.0.1");
await once(server,"listening");
try {
    const child = spawn(chrome,[...(process.argv[6] === "--no-sandbox" ? ["--no-sandbox"] : []),"--headless","--disable-gpu","--no-first-run",
        "--disable-background-networking","--user-data-dir="+profile,"--dump-dom",
        "http://127.0.0.1:"+server.address().port+"/"],{timeout:30000});
    let html="",stderr="";
    child.stdout.on("data",chunk=>html+=chunk);
    child.stderr.on("data",chunk=>stderr+=chunk);
    const [code] = await once(child,"close");
    assert.equal(code,0,stderr);
    assert.match(html,/<body>RENDER_PASS<\/body>/,html+"\n"+stderr);
    console.log("Chromium renderer matched production in 5 successive draws and 2 failure scenarios");
} finally {
    server.close();
}
