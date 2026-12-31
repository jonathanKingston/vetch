#!/usr/bin/env bash
# Install the pinned Linux x86-64 verification tools into a caller-owned folder.
# --quick installs only Rust and Lean (no Aeneas bundle or Chromium), which is all
# the quick CI tier needs.
set -euo pipefail

quick=0
if [[ ${1-} == --quick ]]; then
    quick=1
    shift
fi
if [[ $# != 1 || $(uname -sm) != "Linux x86_64" ]]; then
    echo "usage: $0 [--quick] /path/to/toolchains (Linux x86-64 only)" >&2
    exit 2
fi
app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p -- "$1"
root=$(cd -- "$1" && pwd)
mkdir -p "$root/downloads" "$root/aeneas-bundle" "$root/elan-installer" "$root/chrome"

download() {
    local url=$1 digest=$2 destination=$3
    # Cache archives only. Recheck the pinned digest on every hit, and unpack anew.
    if [[ ! -f $destination ]] || ! printf '%s  %s\n' "$digest" "$destination" | sha256sum --check --strict; then
        rm -f -- "$destination.partial"
        curl --fail --location --silent --show-error --retry 3 "$url" -o "$destination.partial"
        printf '%s  %s\n' "$digest" "$destination.partial" | sha256sum --check --strict
        mv -- "$destination.partial" "$destination"
    fi
    printf '%s  %s\n' "$digest" "$destination" | sha256sum --check --strict
}

download \
    https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz \
    797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 \
    "$root/downloads/elan.tar.gz"
if (( ! quick )); then
    download \
        https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.21-6aaefc2/aeneas-linux-x86_64.tar.gz \
        95f26748677273e24d451bc9e2e02367343121b0a6011b6f842f9f166b40ee97 \
        "$root/downloads/aeneas.tar.gz"
    download \
        https://storage.googleapis.com/chrome-for-testing-public/131.0.6778.85/linux64/chrome-headless-shell-linux64.zip \
        a39e418d96afbc982cfd36432c775b9cbc2ae9a34703db6b0310326cb366057c \
        "$root/downloads/chrome.zip"
    tar -xzf "$root/downloads/aeneas.tar.gz" -C "$root/aeneas-bundle"
    unzip -oq "$root/downloads/chrome.zip" -d "$root/chrome"
fi
tar -xzf "$root/downloads/elan.tar.gz" -C "$root/elan-installer"

export ELAN_HOME="$root/elan"
"$root/elan-installer/elan-init" -y --no-modify-path --default-toolchain none
export PATH="$ELAN_HOME/bin:$PATH"

# Read the project's pins rather than duplicating Rust/Lean versions here.
python3 - "$app/rust-toolchain.toml" "$app/lean-toolchain" <<'PY'
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tomllib
from pathlib import Path

toolchain = tomllib.loads(Path(sys.argv[1]).read_text())["toolchain"]
command = ["rustup", "toolchain", "install", toolchain["channel"],
           "--profile", toolchain["profile"]]
for component in toolchain["components"]:
    command.extend(["--component", component])
for target in toolchain.get("targets", []):
    command.extend(["--target", target])
# Independent install roots. Join both before publishing env.sh, even on failure.
lean = ["elan", "toolchain", "install", Path(sys.argv[2]).read_text().strip()]
with ThreadPoolExecutor(max_workers=1) as pool:
    rust_install = pool.submit(subprocess.run, command, check=True)
    subprocess.run(lean, check=True)
    rust_install.result()
PY

# A portable shell environment for the remaining workflow steps and local runs.
{
    printf 'export ELAN_HOME=%q\n' "$ELAN_HOME"
    printf 'export PATH=%q:"$PATH"\n' "$ELAN_HOME/bin"
    if (( ! quick )); then
        printf 'export AENEAS_DIR=%q\n' "$root/aeneas-bundle"
        printf 'export CHROME=%q\n' "$root/chrome/chrome-headless-shell-linux64/chrome-headless-shell"
    fi
} > "$root/env.sh"

lean --version
if (( quick )); then
    exit 0
fi
"$root/aeneas-bundle/charon" version
"$root/aeneas-bundle/aeneas" -version
"$root/chrome/chrome-headless-shell-linux64/chrome-headless-shell" --version
