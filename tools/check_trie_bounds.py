"""Quote the two locked Unicode trie rows into the independent Lean lookup model.

Pass the host and wasm32 LLBC files from the shared predicate check. Quotation
and source matching happen in Python. No claim about JS or Rust translation
is obtained from the Lean bounds alone.
"""

from llbc import llbc_decls, llbc_path
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from certify_vsimd import AXIOMS, check_reports
from upstream_toolchain_watch import local_pins
from verify_trie_tables import digits, payload, slots, unsigned

KINDS = ("start", "continue")
REPORTS = {
    "safe": "does not depend on any axioms",
    "limit": "depends on axioms: [propext, Quot.sound]",
    "lookup": AXIOMS,
    "tight": "depends on axioms: [propext]",
    "miss": "depends on axioms: [propext]",
    "escapes": "depends on axioms: [propext]",
}


def read(doc, sources, kind):
    tr = doc["translated"]

    def original(decl, filename, name):
        meta = decl["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        file = tr["files"][span["file_id"]]
        text = meta["source_text"]
        if (not meta["is_local"] or llbc_path(meta["name"])[-1] != {"Ident": [name, 0]}
                or file["contents"] != sources[filename] or not text or text not in file["contents"]):
            raise ValueError(f"unmatched declaration of {name} in {filename}")
        return text

    symbol = f"is_xid_{kind}"
    root, = (f for f in llbc_decls(tr["fun_decls"]) if f and f["item_meta"]["started_from"]
             and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": [symbol, 0]})
    if not original(root, "lib.rs", symbol).startswith(f"pub fn {symbol}("):
        raise ValueError(f"unexpected root text for {symbol}")
    trie, leaf, width, base, fallback = slots(doc, root)

    def array(item, name):
        text = original(item, "tables.rs", name)
        static = {"Static": {"is_mut": False, "is_safe": True, "is_thread_local": False}}
        literals = [unsigned(op["Const"]) for op in payload(doc, item)]
        values = bytes(int(value) for tag, value in literals)
        if (item["global_kind"] != static or not text.startswith(f"pub(crate) static {name}: ")
                or f"[u8; {len(values)}]" not in text
                or literals != [["U8", str(x)] for x in values]
                or values != bytes(int(x, 16) for x in re.findall(r"0x([A-Fa-f0-9]{2}),", text))):
            raise ValueError(f"LLBC and locked bytes disagree for {name}")
        return values

    def word(item, name):
        text = original(item, "tables.rs", name)
        tag, value = digits(doc, item)
        if (item["global_kind"] != "NamedConst" or tag != "Usize" or value != str(int(value))
                or text != f"pub(crate) const {name}: usize = {int(value)};"):
            raise ValueError(f"LLBC and locked scalar disagree for {name}")
        return int(value)

    key = kind.upper()
    return (array(trie, f"TRIE_{key}"), array(leaf, "LEAF"), word(width, "CHUNK"),
            word(base, f"LEAF_{key}"), word(fallback, f"ZERO_{key}"))


def quotation(kind, trie, leaf, width, base, fallback):
    top, length = max(trie), len(leaf)
    high = base + top * width // 2 + width - 1
    index = trie.index(top)
    cp = (index + 1) * width * 8 - 1
    miss = len(trie) * width * 8
    bad = next(k for k in range(256) if base + k * width // 2 + width - 1 >= length)
    return f"""
namespace Xid{kind.title()}
open BoundedByteLookup

def table : Table := ⟨{list(trie)}, {width}, {base}, {fallback}⟩

theorem safe : table.Safe {length} {top} := by
  constructor <;> decide +kernel

theorem limit (cp : Nat) : table.offset safe.eager cp ≤ {high} :=
  Table.upper safe cp

theorem lookup (leaf : Leaf {length}) (capacity : Nat) (c : Char) (wide : 2^32 ≤ capacity) :
    ∃ h : table.offset safe.eager c.toNat < {length},
      checked table leaf capacity c.toNat =
        some (direct leaf (table.offset safe.eager c.toNat) c.toNat h) :=
  agrees safe leaf capacity c wide

theorem tight : table.offset safe.eager (Char.ofNat {cp}).toNat = {high} := by decide +kernel
theorem miss : table.offset safe.eager (Char.ofNat {miss}).toNat = {base} := by decide +kernel

def changed := {{table with trie := table.trie.set {index} {bad}}}
theorem escapes : {length} ≤ changed.offset (by decide +kernel) (Char.ofNat {cp}).toNat := by
  decide +kernel

#print axioms safe
#print axioms limit
#print axioms lookup
#print axioms tight
#print axioms miss
#print axioms escapes
end Xid{kind.title()}
"""


def model(root, host, wasm, env):
    from verify_char_predicates import _module

    cache = Path(env.get("CARGO_HOME", Path.home() / ".cargo")) / "registry/cache"
    packages = tomllib.loads((root / "emitter/Cargo.lock").read_text())["package"]
    package, = (p for p in packages if p["name"] == "unicode-ident")
    sources = {name: _module(cache, package, name).decode() for name in ("lib.rs", "tables.rs")}
    rows = []
    for file, size in ((host, 8), (wasm, 4)):
        doc = json.loads(file.read_bytes())
        tr = doc["translated"]
        target, = tr["target_information"]
        if (doc["has_errors"] or doc["charon_version"] != local_pins()["charon_version"]
                or tr["crate_name"] != "unicode_ident" or tr["preset"] != "Aeneas"
                or target["value"]["target_pointer_size"] != size or not tr["runtime_checks"]["overflow_checks"]):
            raise ValueError(f"unexpected byte trie LLBC in {file}")
        rows.append([read(doc, sources, kind) for kind in KINDS])
    if rows[0] != rows[1] or rows[0][0][1] != rows[0][1][1]:
        raise ValueError("byte trie tables disagree between targets or use different leaves")
    source = (root / "tools/fixtures/BoundedByteLookup.lean").read_text()
    source += "\nset_option maxRecDepth 20000\n"
    return source + "".join(quotation(kind, *row) for kind, row in zip(KINDS, rows[0]))


def check_bounds(root, host, wasm, env):
    with TemporaryDirectory(prefix="trie-bounds-") as folder:
        path = Path(folder) / "ConcreteTables.lean"
        path.write_text(model(root, host, wasm, env))
        lean = dict(env, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=local_pins()["lean"])
        result = subprocess.run(["lean", "-j1", "-M1100", "-DElab.async=false", "-DwarningAsError=true", path],
                                cwd=root, env=lean, capture_output=True, text=True, timeout=90)
        expected = [f"'Xid{kind.title()}.{theorem}' {report}"
                    for kind in KINDS for theorem, report in REPORTS.items()]
        check_reports(result, expected, "byte trie bounds")
    print("Lean checked both Unicode byte trie bounds, fallback reads and escaping mutations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("wasm", type=Path)
    files = parser.parse_args()
    check_bounds(Path(__file__).resolve().parent.parent, files.host, files.wasm, os.environ)
