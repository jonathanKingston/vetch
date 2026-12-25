#!/usr/bin/env python3
"""Check the stand-alone Pages export without installing the compiler."""
import re
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.refs = []
        self.ids = set()
        self.policy = ""
        self.feed(text)

    def handle_starttag(self, tag, items):
        attrs = dict(items)
        if attrs.get("id"):
            self.ids.add(attrs["id"])
        if tag == "meta" and (attrs.get("http-equiv") or "").lower() == "content-security-policy":
            self.policy = attrs.get("content", "")
        for key in ("src", "href", "poster", "srcset"):
            value = attrs.get(key)
            if not value:
                continue
            navigation = key == "href" and tag in ("a", "area")
            if key == "srcset" and not value.startswith("data:"):
                self.refs.extend((item.strip().split()[0], False) for item in value.split(",") if item.strip())
            else:
                self.refs.append((value, navigation))

    handle_startendtag = handle_starttag


def main():
    root = Path(sys.argv[1]).resolve()
    files = [p for p in root.rglob("*") if p.is_file()]
    pages = {
        p: Page(p.read_text(encoding="utf-8"))
        for p in files if p.suffix == ".html" and "source" not in p.relative_to(root).parts
    }
    errors = [f"Unexpected symlink: {p}" for p in root.rglob("*") if p.is_symlink()]
    if root / "index.html" not in pages:
        errors.append("Missing homepage")

    def check(source, value, navigation):
        u = urlsplit(value)
        if u.scheme in ("data", "blob") and not navigation:
            return
        if u.scheme or u.netloc:
            if not navigation or u.scheme not in ("http", "https", "mailto"):
                errors.append(f"{source.relative_to(root)}: disallowed URL: {value}")
            return
        target = (root / unquote(u.path).lstrip("/") if u.path.startswith("/") else
                  source.parent / unquote(u.path) if u.path else source).resolve()
        if target.is_dir():
            target /= "index.html"
        if not target.is_relative_to(root) or not target.is_file():
            errors.append(f"{source.relative_to(root)}: missing local target: {value}")
        elif u.fragment and target in pages and unquote(u.fragment) not in pages[target].ids:
            errors.append(f"{source.relative_to(root)}: missing local fragment: {value}")

    for path, page in pages.items():
        if "default-src 'none'" not in page.policy or "script-src 'self'" not in page.policy:
            errors.append(f"{path.relative_to(root)}: missing same-origin page policy")
        for value, navigation in page.refs:
            check(path, value, navigation)

    for path in files:
        if path.suffix == ".css" and "source" not in path.relative_to(root).parts:
            css = path.read_text(encoding="utf-8")
            for match in re.finditer(r"""url\(\s*['"]?([^'")]+)['"]?\s*\)""", css, re.I):
                check(path, match[1].strip(), False)

    if errors:
        sys.exit("\n".join(sorted(set(errors))))
    print(f"Checked {len(pages)} HTML pages and their local assets")


if __name__ == "__main__":
    main()
