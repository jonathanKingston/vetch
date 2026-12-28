"""Preserve evidence from fixed browser output directories before the main build."""

from pathlib import Path
import tempfile


# Each of these producers requires a fresh directory. Keep the URL stable
# for the browser checks and leave the scanner and Todo run histories alone.
FIXED = {"aeneas-" + name for name in """
boolean-map checked-chain checked-neg checked-returns checked-words consumed copy-choices
copy-projections direct-reads direct-results enum-helpers enum-results field-arithmetic
field-paths field-stores finite-vector generic-module indexed-edits instances live-copy
live-selection live-selection-second mapped-reads mixed-borrowed-writes mixed-reads
mixed-result-reads mixed-text-reads negation nested-options nested-outputs nested-reads
option-arithmetic option-field-sums option-inputs owned-literals owned-projection
paired-reads payload-module payload-observers payload-records pick-outputs
promoted-choices scalar-dispatch scalar-results sections selected-loops
selected-remainder signed-casts signed-classification signed-copy-records signed-matches
signed-operations tagged-reads tagged-results text-moves text-projections
text-replacement vector-module word-bits word-methods word-outputs wrapping-neg
wrapping-words record-module u8 outer-break loop-module named-factories standalone-json
""".split()}
# These adjacent producers reset their own directories, including nested
# record witnesses. Save their previous evidence before they do so.
RESET = {"aeneas-records", "aeneas-options", "empty-records", "aeneas-codec-actions",
         "aeneas-collection-actions", "aeneas-storage-text"}


def archive_previous(fixtures):
    if fixtures.is_symlink():
        raise ValueError(f"expected a browser fixture directory at {fixtures}")
    existing = []
    for name in sorted(FIXED | RESET):
        path = fixtures / name
        if path.is_symlink() or (path.exists() and not path.is_dir()):
            raise ValueError(f"expected a browser fixture directory at {path}")
        if path.is_dir():
            existing.append(path)
    if not existing:
        return None
    archive = Path(tempfile.mkdtemp(prefix="browser-fixtures-previous-", dir=fixtures.parent))
    for path in existing:
        path.rename(archive / path.name)
    return archive


if __name__ == "__main__":
    history = archive_previous(Path(__file__).resolve().parents[1] / "target/browser-fixtures")
    if history is not None:
        print(f"Saved previous browser fixture evidence in {history}")
