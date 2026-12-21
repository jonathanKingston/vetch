#!/usr/bin/env python3
"""Build or check one standalone Vetch demo module."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CHARON_COMMIT = "e24d723784bbaf54f33165d3b50ef1fe056de168"
TOOLCHAIN = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]


def run(executable, *args, cwd=None, env=None):
    command = [str(executable), *map(str, args)]
    result = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        detail = "\n".join((result.stdout + result.stderr).splitlines()[-80:])
        raise ValueError(f"{shlex.join(command)} failed ({result.returncode}):\n{detail}")
    return result.stdout.strip()


def publish(outputs, check):
    if check:
        for staged, output in outputs:
            if not output.is_file() or output.read_bytes() != staged.read_bytes():
                raise ValueError(f"generated output is missing or stale: {output}")
        return

    nearby = []
    try:
        for staged, output in outputs:
            output.parent.mkdir(parents=True, exist_ok=True)
            fd, name = tempfile.mkstemp(prefix=f".{output.name}.", dir=output.parent)
            os.close(fd)
            nearby.append((Path(name), output))
            shutil.copyfile(staged, name)
            os.chmod(name, output.stat().st_mode & 0o777 if output.is_file() else 0o644)
        for staged, output in nearby:
            os.replace(staged, output)
    finally:
        for staged, _ in nearby:
            staged.unlink(missing_ok=True)


WEB_CRATE = ROOT / "browser-rust" / "js-dom"
WEB_PROFILES = {
    "tab-audio": ("tab_audio", "web_media_profile.rs"),
    "pointer-events": ("pointer_events", "web_pointer_profile.rs"),
    "audio-buffer": ("audio_buffer", "audio_buffer_profile.rs"),
    "file-read": ("file_read", "web_file_profile.rs"),
    "canvas-pixels": ("canvas_pixels", "canvas_pixels_profile.rs"),
    "canvas-art": ("canvas_art", None),
    "canvas-download": ("canvas_download", "canvas_download_profile.rs"),
}


def prepare_web_profiles(executable, temp, web_profile, profile_api, browser_manifest, manifest):
    profiles = [(web_profile, profile_api)]
    if profile_api is None:
        # A composed profile supplies entry points. Each leaf owns its ABI.
        names = manifest.pop("profiles", None)
        if not isinstance(names, list) or not names or "bindings" in manifest:
            raise ValueError("expected a nonempty profile list without inline bindings")
        profiles = []
        manifest["bindings"] = {}
        for key in names:
            if not isinstance(key, str) or key not in WEB_PROFILES:
                raise ValueError(f"unknown web profile {key!r}")
            profile, api = WEB_PROFILES[key]
            part = json.loads((WEB_CRATE / "profiles" / f"{profile}.json").read_text())
            if not api or part.get("modules") or manifest["bindings"].keys() & part["bindings"].keys():
                raise ValueError(f"cannot compose browser profile {profile}")
            profiles.append((profile, api))
            manifest["bindings"].update(part["bindings"])
        browser_manifest = temp / "combined.json"
        browser_manifest.write_text(json.dumps(manifest))
    for profile, _ in profiles:
        staged_rust = temp / f"{profile}_imports.rs"
        run(executable, WEB_CRATE / "profiles" / f"{profile}.json", "--rust-declarations", staged_rust)
        publish([(staged_rust, WEB_CRATE / "src" / staged_rust.name)], check=True)
    return profiles, browser_manifest


def extract_web_profile(charon, temp, source, crate, profiles, llbc, env):
    # Only extract the selected web module. The ordinary js-dom wrappers have a
    # different host ABI and are not part of this application's output.
    web = temp / "web"
    (web / "src").mkdir(parents=True)
    shutil.copyfile(WEB_CRATE / "Cargo.toml", web / "Cargo.toml")
    modules = []
    for profile, api in profiles:
        shutil.copyfile(temp / f"{profile}_imports.rs", web / "src" / f"{profile}_imports.rs")
        modules.append((WEB_CRATE / "src" / api).read_text())
    (web / "src" / "lib.rs").write_text("\n".join(modules))
    app = temp / "app"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(source, app / "src" / "lib.rs")
    (app / "Cargo.toml").write_text(
        '[package]\n'
        f'name = "{crate}"\n'
        'version = "0.0.0"\nedition = "2024"\n'
        '[dependencies]\njs-dom = { path = "../web" }\n'
    )
    (temp / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["app", "web"]\n')
    run(charon, "cargo", "--merge-crates", "--merged-crate-name", crate,
        "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
        f"--dest-file={llbc}", "--", "--offline", "--workspace", cwd=temp,
        env={**env, "CARGO_TARGET_DIR": str(temp / "cargo-target"), "RUSTUP_TOOLCHAIN": TOOLCHAIN})


def build(args):
    source = args.source.resolve(strict=True)
    output = args.output.absolute()
    if source.suffix != ".rs" or output.suffix != ".mjs":
        raise ValueError("expected a .rs source and .mjs output")
    bindings = args.bindings or source.with_name("bindings.json")
    browser_manifest = args.browser_bindings
    browser_output = args.browser_output
    web_profile, profile_api = WEB_PROFILES.get(args.web_profile, (None, None))
    if web_profile:
        if browser_manifest or args.bindings:
            raise ValueError("--web-profile supplies its own browser bindings")
        browser_manifest = WEB_CRATE / "profiles" / f"{web_profile}.json"
    if bool(browser_manifest) != bool(browser_output):
        raise ValueError("choose a web profile or browser manifest with --browser-output")
    if args.browser_bindgen and not browser_manifest:
        raise ValueError("--browser-bindgen requires browser bindings")
    if browser_manifest:
        browser_manifest = browser_manifest.resolve(strict=True)
        browser_output = browser_output.absolute()
        manifest = json.loads(browser_manifest.read_text())
        if (not isinstance(manifest, dict) or manifest.get("core") != "./" + output.name
                or output.parent.resolve() != browser_output.parent.resolve()):
            raise ValueError("browser output and Rust module must be adjacent and match the browser manifest core path")
        if browser_output.suffix != ".mjs" or browser_output.resolve() == output.resolve():
            raise ValueError("browser output must be a distinct .mjs file")
    charon = Path(args.charon).resolve(strict=True)
    emitter = Path(args.emitter).resolve(strict=True)
    if not run(charon, "version").endswith(f"({CHARON_COMMIT})"):
        raise ValueError(f"Charon must be pinned to {CHARON_COMMIT}")
    if run(charon, "toolchain-version") != TOOLCHAIN:
        raise ValueError(f"Charon toolchain must be {TOOLCHAIN}")
    crate = re.sub(r"[^a-zA-Z0-9_]", "_", source.stem)
    if not crate or crate[0].isdigit():
        crate = "demo_" + crate

    with tempfile.TemporaryDirectory(prefix="vetch-demo-") as directory:
        temp = Path(directory).resolve()
        llbc = temp / f"{crate}.llbc"
        staged = (temp / "core") / output.name
        staged.parent.mkdir()
        outputs = [(staged, output)]
        if browser_manifest:
            executable = Path(args.browser_bindgen or os.getenv("VETCH_BROWSER_BINDGEN")
                              or emitter.with_name("browser-host-bindgen")).resolve(strict=True)
            if web_profile:
                profiles, browser_manifest = prepare_web_profiles(
                    executable, temp, web_profile, profile_api, browser_manifest, manifest)
            staged_browser = (temp / "browser") / browser_output.name
            staged_browser.parent.mkdir()
            run(executable, browser_manifest, staged_browser)
            if not args.bindings:
                bindings = temp / "bindings.json"
                run(executable, browser_manifest, "--bindings", bindings, browser_output.name)
            outputs.append((staged_browser, browser_output))
        extraction_env = {**os.environ, "RUST_LOG": "error"}
        if web_profile:
            extract_web_profile(charon, temp, source, crate, profiles, llbc, extraction_env)
        else:
            run(charon, "rustc", "--preset=aeneas", "--sysroot=default",
                "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
                "--crate-name", crate, "--crate-type=lib", "--edition=2024",
                "--out-dir", temp, source.name, cwd=source.parent, env=extraction_env)
        bindings = bindings.resolve(strict=True)
        if browser_manifest:
            arities = temp / "export-arities.json"
            run(emitter, llbc, staged, bindings, "--export-arities", arities)
            run(executable, browser_manifest, "--check-exports", arities)
        else:
            run(emitter, llbc, staged, bindings)
        publish(outputs, args.check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bindings", type=Path, help="defaults to bindings.json beside source")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--charon", default=os.getenv("CHARON"), help="defaults to CHARON")
    parser.add_argument("--emitter", default=os.getenv("VETCH_EMITTER"), help="defaults to VETCH_EMITTER")
    parser.add_argument("--browser-bindings", type=Path, help="optional browser binding manifest")
    parser.add_argument("--browser-output", type=Path, help="output for generated browser bindings")
    parser.add_argument("--web-profile", choices=sorted(WEB_PROFILES),
                        help="use an API and browser host profile maintained by js-dom")
    parser.add_argument("--browser-bindgen", type=Path,
                        help="defaults to VETCH_BROWSER_BINDGEN or the emitter's sibling binary")
    args = parser.parse_args()
    if not args.charon or not args.emitter:
        parser.error("pass --charon and --emitter, or set CHARON and VETCH_EMITTER")
    try:
        build(args)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
