"""Build a local comparison from immutable Pages inputs and the canvas-art controller."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from build_demo import ROOT, publish

PAGES = "6051a894bd3478ced6223a2ad62812211d071b62"
INPUTS = ("dither", "glitch", "sequencer/clock", "vetch.css", "site-header.css",
          "vetch-pod.svg", "vetch-wordmark.svg")
STAGE = ROOT / "target/canvas-art"
SCALAR = "07df53f42ac5278b4e66dce07da1d23de65230cff752d1f3abc7432379b2a18f"


def at_revision(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def link(source, route):
    """Link only the pinned page's pixel and download sites to generated exports.

    Keep existing JS expressions for the selected engine, current frame and
    download filename. Only the ES imports, ABI calls and byte views are new.
    """
    imports = set()

    def call(name, *args):
        imports.add(name)
        return name + "(" + ", ".join(args) + ")"

    def frame(name, image, *extras):
        # All images in the pinned Glitch adapter own a full RGBA8 buffer.
        view = "new Uint8Array((" + image + ").data.buffer)"
        return call(name, view, f"({image}).width", f"({image}).height", *extras)

    if route == "dither":
        # The old click handler is replaced by the Rust mount listener.
        source, saves = re.subn(r"^save\.addEventListener\('click'.*\n", "", source, flags=re.M)
        if saves != 1:
            raise ValueError("unexpected print save handler")
        begin = source.index(",rgba=ctx.getImageData")
        end = source.index("status.textContent=", begin)
        mask = source[source.index("const mask=", begin):source.index(", image=", begin)]
        luma = call("read_luma", "w", "h")
        paint = call("print_mask", "mask", "w", "h")
        source = source[:begin] + f",luma=new Uint8Array({luma});\n    {mask};\n    {paint};" + source[end:]
    else:
        begin = source.index("  const c=document.createElement", source.index("el('save').onclick"))
        end = source.index("\n};", begin)
        filename = source[source.index("a.download=", begin) + len("a.download="):source.index(";a.click()", begin)]
        source = source[:begin] + "  " + frame("export_glitch", "rendered", filename) + ";" + source[end:]
        source, sites = re.subn(
            r"ctx\.putImageData\(([a-zA-Z?:]+),0,0\)",
            lambda match: frame("show_glitch", match[1]), source)
        if sites != 3:
            raise ValueError("unexpected Glitch display sites")
    if any(old in source for old in (".toBlob(", ".createObjectURL(", ".putImageData(")):
        raise ValueError("unconverted display or save operation")
    return "import { " + ", ".join(sorted(imports)) + " } from '../art-core.mjs';\n" + source


def stage(check):
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        output = temp / "candidate"
        subprocess.run([sys.executable, ROOT / "tools/build_demo.py", ROOT / "examples/canvas-art/art.rs",
                        output / "art-core.mjs", "--web-profile", "canvas-art",
                        "--browser-output", output / "art-host.mjs"], check=True)
        paths = at_revision("ls-tree", "-r", "--name-only", PAGES, "--", *INPUTS).decode().splitlines()
        for path in paths:
            data = at_revision("show", f"{PAGES}:{path}")
            for variant in ["baseline", "candidate"]:
                dest = temp / variant / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
        runtime = (output / "dither/scalar.mjs").read_bytes()
        if digest(runtime) != SCALAR or runtime != (output / "glitch/scalar.mjs").read_bytes():
            raise ValueError("unexpected scalar runtime")
        (output / "scalar.mjs").write_bytes(runtime)
        for path in ("dither/main.mjs", "glitch/glitch.mjs"):
            adapter = output / path
            adapter.write_text(link(adapter.read_text(), path.split("/")[0]))
        # The export surface stays independent of Glitch's Show original switch.
        html = output / "glitch/index.html"
        html.write_text(html.read_text().replace("</main>", '<div hidden><canvas id="export"></canvas></div></main>'))
        files = sorted(p for p in temp.rglob("*") if p.is_file())
        receipt = temp / "receipt.json"
        receipt.write_text(json.dumps({
            "pages": PAGES,
            "generated": ["art-core.mjs", "art-host.mjs"],
            "linked_legacy": ["dither/main.mjs", "glitch/glitch.mjs"],
            "sha256": {str(p.relative_to(temp)): digest(p.read_bytes()) for p in files},
        }, indent=2) + "\n")
        publish([(p, STAGE / p.relative_to(temp)) for p in [*files, receipt]], check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    stage(parser.parse_args().check)
