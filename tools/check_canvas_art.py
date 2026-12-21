"""Compare the two staged sites in real Chromium. No scripts are injected into either page."""
from functools import partial
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
from pathlib import Path
import re
from threading import Thread

from PIL import Image
from playwright.sync_api import expect, sync_playwright

STAGE = Path(__file__).resolve().parents[1] / "target/canvas-art"
MODES = ("js", "wasm", "js-vm", "wasm-vm")


def upload(kind, w, h):
    # Deliberately exercise alpha compositing, odd widths and scaling.
    image = Image.frombytes("RGBA", (w, h), bytes(range(256)) * (w*h//64 + 1))
    if kind == "jpeg":
        image = image.convert("RGB")
    data = BytesIO()
    image.save(data, format=kind)
    return dict(name="local." + kind, mimeType="image/" + kind, buffer=data.getvalue())


def rgba(png):
    with Image.open(BytesIO(png)) as image:
        assert image.format == "PNG"
        return image.size, hashlib.sha256(image.convert("RGBA").tobytes()).hexdigest()


def exercise(page, origin, version, demo):
    frames = {}
    print_demo = demo == "dither"
    canvas = page.locator("#after" if print_demo else "#art")
    upload_input = page.locator("#photo" if print_demo else "#upload")
    status = page.locator("#status")
    save = page.locator("#save")

    def capture(label, size):
        expect(save).to_be_enabled()
        expect(canvas).to_have_attribute("width", str(size[0]))
        expect(canvas).to_have_attribute("height", str(size[1]))
        # Wait for the browser's display frame before pressing Save.
        preview = rgba(canvas.screenshot())
        with page.expect_download() as event:
            save.click()
        download = event.value
        filename = "two-ink-print.png" if print_demo else f"vetch-glitch-{page.locator('#seed').input_value()}.png"
        assert download.suggested_filename == filename
        assert download.url.startswith("blob:" + origin + "/")
        png = rgba(download.path().read_bytes())
        assert png[0] == size
        frames[label] = (filename, png, preview)

    page.goto(f"{origin}/{version}/{demo}/")
    sample = (336, 224) if print_demo else (640, 420)
    capture("sample", sample)
    for mode in MODES:
        page.locator("#engine").select_option(mode)
        key = "engine" if print_demo else "mode"
        expect(page).to_have_url(re.compile(rf"[?]{key}={mode}$"))
        capture(mode, sample)
        assert frames[mode][1] == frames["sample"][1]
    page.set_viewport_size({"width": 390, "height": 844})
    capture("resized", sample)
    assert frames["resized"][1] == frames["sample"][1]

    for kind, w, h in (("png", 960, 480), ("jpeg", 113, 77), ("webp", 81, 117)):
        upload_input.set_input_files(upload(kind, w, h))
        size = ((384, 192) if print_demo else (720, 360)) if w == 960 else (w, h)
        if not print_demo:
            expect(status).to_have_text("Image opened locally.")
        capture(kind, size)
    if not print_demo:
        for preset in ("chroma", "signal", "tape"):
            page.locator(f'[data-preset="{preset}"]').click()
            capture(preset, size)
        page.locator("#seed").fill("3456")
        capture("seed", size)
        page.locator("#original").click()
        capture("original", size)
        assert frames["original"][1] == frames["seed"][1]
        assert frames["original"][2] != frames["seed"][2]
        if version == "candidate":
            export = page.locator("#export")
            expect(export).to_be_hidden()
            expect(export).to_have_attribute("width", "1")
            expect(export).to_have_attribute("height", "1")
    upload_input.set_input_files(dict(name="bad.png", mimeType="image/png", buffer=b"invalid"))
    expect(status).to_contain_text(re.compile("decode"))
    page.locator("#sample").click()
    capture("restore", sample)
    return frames


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def main():
    handler = partial(Handler, directory=str(STAGE))
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server, sync_playwright() as runner:
        Thread(target=server.serve_forever, daemon=True).start()
        origin = f"http://127.0.0.1:{server.server_port}"
        browser = runner.chromium.launch()
        try:
            for demo in ("dither", "glitch"):
                results = {}
                for version in ("baseline", "candidate"):
                    context = browser.new_context(viewport={"width": 1280, "height": 900},
                                                  service_workers="block", accept_downloads=True)
                    errors, paths = [], set()
                    def same_origin(route):
                        if route.request.url.startswith(origin + "/"):
                            paths.add(route.request.url.removeprefix(origin))
                            route.continue_()
                        else:
                            errors.append(route.request.url)
                            route.abort()
                    context.route("**/*", same_origin)
                    page = context.new_page()
                    page.on("pageerror", lambda e: errors.append(str(e)))
                    page.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)
                    results[version] = exercise(page, origin, version, demo)
                    if version == "candidate":
                        assert {"/candidate/art-core.mjs", "/candidate/art-host.mjs"} <= paths
                    assert not errors, errors
                    context.close()
                for label, expected in results["baseline"].items():
                    actual = results["candidate"][label]
                    assert actual == expected, (demo, label, expected, actual)
                print(f"Chromium {browser.version} {demo} matched {len(results['baseline'])} downloads and previews")
        finally:
            browser.close()
            server.shutdown()


if __name__ == "__main__":
    main()
