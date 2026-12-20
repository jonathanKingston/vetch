"""Check generated js-dom wrappers against web-sys for the same Web IDL members.

For every wrapper that projects a Web IDL member, web-sys must have a method of
the same name on the receiver's interface chain. The wrapper returns `Result`
exactly when web-sys catches exceptions for it, and `Option` exactly when
web-sys returns one. Handle types may differ (js-dom has no `Node`, so `&Element`
stands in and returned nodes may be dropped). Free functions are compared with
the member on the object they implicitly use (`document`, `location`).
Adapter helpers such as `set_id` have no Web IDL counterpart and are skipped.

Known differences live in tools/websys_parity_gaps.json. A difference missing
from that file fails, and so does a listed gap that no longer occurs, so the
list can only shrink.

usage: websys_parity.py DOM_IDL_MEMBERS_JSON [--write-gaps]
"""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
GAPS = ROOT / "tools/websys_parity_gaps.json"

# web-sys flattens mixins into the including interface, so the chain only
# follows inheritance.
CHAINS = {
    "Element": ["Element", "Node", "EventTarget"],
    "HTMLElement": ["HtmlElement", "Element", "Node", "EventTarget"],
    "HTMLInputElement": ["HtmlInputElement", "HtmlElement", "Element", "Node", "EventTarget"],
    "Document": ["Document", "Node", "EventTarget"],
    "DOMTokenList": ["DomTokenList"],
    "NodeList": ["NodeList"],
    "HTMLCollection": ["HtmlCollection"],
    "DOMRect": ["DomRect", "DomRectReadOnly"],
    "CSSStyleDeclaration": ["CssStyleDeclaration"],
    "HTMLCanvasElement": ["HtmlCanvasElement", "HtmlElement", "Element", "Node", "EventTarget"],
    "CanvasRenderingContext2D": ["CanvasRenderingContext2d"],
    "Performance": ["Performance", "EventTarget"],
    "console": ["console"],
    "DOMStringMap": ["DomStringMap"],
    "InputEvent": ["InputEvent", "UiEvent", "Event"],
    "FocusEvent": ["FocusEvent", "UiEvent", "Event"],
    "SubmitEvent": ["SubmitEvent", "Event"],
    "Event": ["Event"],
    "KeyboardEvent": ["KeyboardEvent", "UiEvent", "Event"],
    "MouseEvent": ["MouseEvent", "UiEvent", "Event"],
    "Location": ["Location"],
    "EventTarget": ["EventTarget"],
    "Window": ["Window", "EventTarget"],
    "Storage": ["Storage"],
}

DECLARATION = re.compile(
    r"#\[wasm_bindgen\((?P<attrs>[^\]]*)\)\]\s*"
    r'(?:#\[(?:[^\]"]|"(?:[^"\\]|\\.)*")*\]\s*)*'
    r"pub fn (?P<name>\w+)\s*\((?P<params>[^;]*?)\)\s*(?:->\s*(?P<ret>[^;]+?))?\s*;",
    re.S,
)


def web_sys_root():
    metadata = subprocess.run(
        ["cargo", "metadata", "--locked", "--format-version", "1",
         "--manifest-path", ROOT / "tools/websys-parity/Cargo.toml"],
        check=True, capture_output=True, text=True,
    )
    for package in json.loads(metadata.stdout)["packages"]:
        if package["name"] == "web-sys":
            return Path(package["manifest_path"]).parent
    raise SystemExit("web-sys is missing from tools/websys-parity")


def declarations(root, class_name):
    source = (root / f"src/features/gen_{class_name}.rs").read_text()
    found = {}
    for match in DECLARATION.finditer(source):
        ret = " ".join((match["ret"] or "()").split())
        found.setdefault(match["name"], {
            "catch": re.search(r"\bcatch\b", match["attrs"]) is not None,
            "returns": ret,
        })
    return found


def shape(returns):
    result = returns.startswith("Result<")
    inner = returns[len("Result<"):] if result else returns
    return result, inner.startswith("Option<")


def compare(entries, root):
    cache = {}
    differences = {}
    for entry in entries:
        if entry["interface"] is None:
            continue
        chain = CHAINS[entry["interface"]]
        key = f'{entry["owner"] or "js_dom"}::{entry["rust"]}'
        found = None
        for class_name in chain:
            if class_name not in cache:
                cache[class_name] = declarations(root, class_name)
            if entry["rust"] in cache[class_name]:
                found = cache[class_name][entry["rust"]]
                break
        if found is None:
            differences[key] = ["name"]
            continue
        ours_result, ours_option = shape(entry["returns"])
        theirs_result, theirs_option = shape(found["returns"])
        issues = []
        if ours_result != found["catch"] or ours_result != theirs_result:
            issues.append("result")
        if ours_option != theirs_option:
            issues.append("option")
        if issues:
            differences[key] = issues
    return differences


def self_check(root):
    """Guard the parser against silently reading web-sys differently."""
    element = declarations(root, "Element")
    expected = {
        "matches": (True, "Result<bool, JsValue>"),
        "get_attribute": (False, "Option<::alloc::string::String>"),
        "set_class_name": (False, "()"),
    }
    for name, (catch, returns) in expected.items():
        if (element.get(name, {}).get("catch"), element.get(name, {}).get("returns")) != (catch, returns):
            raise SystemExit(f"web-sys parser misread Element::{name}: {element.get(name)}")


def main():
    members = json.loads(Path(sys.argv[1]).read_text())
    root = web_sys_root()
    self_check(root)
    differences = compare(members, root)
    if "--write-gaps" in sys.argv[2:]:
        GAPS.write_text(json.dumps(differences, indent=2, sort_keys=True) + "\n")
        print(f"Wrote {len(differences)} web-sys parity gaps.")
        return
    gaps = json.loads(GAPS.read_text())
    unexpected = {k: v for k, v in differences.items() if gaps.get(k) != v}
    stale = sorted(k for k in gaps if k not in differences)
    for key, issues in sorted(unexpected.items()):
        print(f"web-sys parity: {key} differs ({', '.join(issues)}); expected {gaps.get(key)}")
    for key in stale:
        print(f"web-sys parity: {key} now matches; remove it from {GAPS.name}")
    if unexpected or stale:
        raise SystemExit(1)
    checked = sum(1 for m in members if m["interface"])
    print(f"{checked} js-dom wrappers match web-sys apart from {len(gaps)} tracked gaps.")


if __name__ == "__main__":
    main()
