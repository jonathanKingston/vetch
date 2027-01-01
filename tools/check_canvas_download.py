"""Test the generated canvas-download profile in Chromium. See examples/canvas-download."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import struct
from threading import Thread

from playwright.sync_api import Error, expect, sync_playwright


def check_png(page, button, filename, size, message):
    with page.expect_download() as pending:
        page.locator("#" + button).click()
    download = pending.value
    assert download.suggested_filename == filename
    data = download.path().read_bytes()
    assert data.startswith(b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR")
    assert struct.unpack(">II", data[16:24]) == size
    assert data.endswith(b"IEND\xaeB\x60\x82")
    expect(page.locator("#status")).to_have_text(message)
    return download.url


def check_live(probe, url):
    probe.goto(url)
    expect(probe.locator("img")).to_have_attribute("src", url)
    probe.goto("about:blank")


def check_revoked(probe, url):
    try:
        probe.goto(url)
    except Error as error:
        if "ERR_FILE_NOT_FOUND" in str(error):
            return
        raise
    raise AssertionError("Object URL is still accessible")


def check(browser, origin):
    context = browser.new_context(accept_downloads=True, service_workers="block")
    page = context.new_page()
    failures, downloads = [], []
    page.on("download", lambda item: downloads.append(item.url))
    page.on("pageerror", lambda error: failures.append(str(error)))

    def local(route):
        if route.request.url.startswith(origin + "/"):
            route.continue_()
        else:
            failures.append(route.request.url)
            route.abort()

    context.route("**/*", local)
    page.clock.install(time="2026-01-01T00:00:00Z")
    page.clock.pause_at("2026-01-01T00:00:05Z")
    page.goto(origin + "/index.html")
    probe = context.new_page()
    first = check_png(page, "print", "two-ink-print.png", (336, 224), "Print requested")
    assert first.startswith("blob:" + origin + "/")
    check_live(probe, first)
    page.clock.fast_forward(1501)
    check_revoked(probe, first)
    probe.close()
    probe = context.new_page()

    second = check_png(page, "glitch", "vetch-glitch-42.png", (640, 420), "Glitch requested")
    check_live(probe, second)
    # Keep this document alive to distinguish explicit cleanup from navigating
    # away, which can also invalidate object URLs.
    page.locator("html").dispatch_event("pagehide")
    check_revoked(probe, second)
    probe.close()

    for path in ("/empty.html", "/missing.html"):
        page.goto(origin + path)
        page.locator("#print").click()
        expect(page.locator("#status")).to_have_text("Export failed")
    assert downloads == [first, second]
    assert not failures, failures
    context.close()


def main():
    root = Path(__file__).resolve().parents[1] / "target/canvas-download"
    files = {"/" + name: (root / name).read_bytes() for name in (
        "index.html", "canvas-download-core.mjs", "canvas-download-host.mjs")}
    html = files["/index.html"]
    files["/empty.html"] = html.replace(b'width="336"', b'width="0"')
    files["/missing.html"] = html.replace(b'id="after"', b'id="missing"')

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            if self.path not in files:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/javascript" if self.path.endswith(".mjs") else "text/html")
            self.end_headers()
            self.wfile.write(files[self.path])

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server, sync_playwright() as runner:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            browser = runner.chromium.launch()
            check(browser, f"http://127.0.0.1:{server.server_port}")
            print(f"Chromium {browser.version} passed PNG downloads, cleanup and failed exports")
            browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
