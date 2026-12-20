"""Plant bugs in the printed DOM guards and check browser_guards_diff.mjs catches each one.

Usage: python3 tools/test_browser_guards_mutants.py <guards.mjs>
where <guards.mjs> is `lean --run proof/BrowserBoundary.lean guards`.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

# (description, text in the printed guards, replacement)
MUTANTS = [
    ("u32 rejects -0, which storage keeps",
     'value <= 4294967295, "u32"', 'value <= 4294967295 && !Object.is(value, -0), "u32"'),
    ("i32 accepts -0", '&& !Object.is(value, -0), "i32"', ', "i32"'),
    ("counts enumerable keys only, as the hand-written guards did",
     "Object.getOwnPropertyNames(value).length === 1", "Object.keys(value).length === 1"),
    ("text accepts lone surrogates",
     'typeof value === "string" && value.isWellFormed()', 'typeof value === "string"'),
    ("u32 rejects 0", "value >= 0 &&", "value > 0 &&"),
    ("u32 rejects its maximum", "value <= 4294967295", "value < 4294967295"),
    ("i32 rejects its minimum", "value >= -2147483648", "value > -2147483648"),
    ("records accept arrays", "&& !Array.isArray(value)\n", "\n"),
    ("result errors skip the DOMException check", "else domError(value.err);", "else text(value.err);"),
    ("snapshots skip their tasks",
     "for (let i = 0; i < value.tasks.length; i++) savedTask(value.tasks[i]);", ""),
    ("snapshots skip the last task", "i < value.tasks.length", "i < value.tasks.length - 1"),
    ("saved tasks skip the title", "text(value.title);", ""),
    ("f64 accepts bigints",
     'typeof value === "number", "f64"', '(typeof value === "number" || typeof value === "bigint"), "f64"'),
    ("callbacks accept anything", 'typeof value === "function", "callback"', 'true, "callback"'),
    ("unit accepts null", 'value === undefined, "unit"', 'value == undefined, "unit"'),
]
# Not planted: `optionalSnapshot` returning null for any error, not just a
# TypeError. On plain data the guards throw nothing else, so that mutant
# behaves the same.


def caught(result, description):
    if result.returncode == 0:
        return False
    if (result.returncode == 3 and result.stdout == "GUARD_MODEL_MISMATCH\n"
            and not result.stderr):
        return True
    raise SystemExit(f"guard comparison failed for {description} (exit {result.returncode})\n"
                     f"{result.stdout}{result.stderr}")


def main():
    guards = Path(sys.argv[1]).read_text(encoding="utf-8")
    survivors = []
    with tempfile.TemporaryDirectory() as scratch:
        for description, before, after in MUTANTS:
            if before not in guards:
                raise SystemExit(f"mutant no longer applies: {description}")
            mutant = Path(scratch) / "guards.mjs"
            mutant.write_text(guards.replace(before, after, 1), encoding="utf-8")
            result = subprocess.run(
                ["node", "tools/browser_guards_diff.mjs", str(mutant), "400", "1", "--mutant"],
                capture_output=True, text=True)
            if not caught(result, description):
                survivors.append(description)
    if survivors:
        raise SystemExit("guard mutants not caught: " + "; ".join(survivors))
    print(f"All {len(MUTANTS)} guard mutants caught.")


if __name__ == "__main__":
    main()
