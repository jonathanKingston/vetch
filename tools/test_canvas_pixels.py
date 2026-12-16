"""Exercise the built canvas-pixels fixture with headless Chromium."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Thread


def check_fixture(chrome, site):
    modules = ["canvas-pixels-host.mjs", "canvas-pixels-core.mjs", "scalar.mjs"]
    files = {"/" + name: (site / name).read_bytes() for name in modules}
    module_paths = set(files)
    html = (site / "index.html").read_bytes()
    files["/index.html"] = html
    files["/missing.html"] = html.replace(b'id="after"', b'id="missing"')
    seen = set()

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            seen.add(self.path)
            if self.path not in files:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/javascript" if self.path.endswith(".mjs") else "text/html")
            self.end_headers()
            self.wfile.write(files[self.path])

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            for path, expected in [("/index.html", "Printed"), ("/missing.html", "Could not render")]:
                seen.clear()
                with tempfile.TemporaryDirectory() as profile:
                    result = subprocess.run([
                        chrome, "--headless", "--disable-background-networking", "--disable-gpu",
                        "--no-first-run", f"--user-data-dir={profile}", "--dump-dom",
                        f"http://127.0.0.1:{server.server_port}{path}",
                    ], capture_output=True, check=True, text=True, timeout=30)
                if seen != module_paths | {path} or (
                        f'<output id="status">{expected}</output>' not in result.stdout):
                    raise SystemExit(f"{path} failed ({seen})\n{result.stdout}\n{result.stderr}")
                print(f"{path} passed ({expected})")
        finally:
            server.shutdown()


if __name__ == "__main__":
    check_fixture(sys.argv[1], Path(__file__).resolve().parents[1] / "target/canvas-pixels")
