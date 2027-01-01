"""Exercise the three packaged pages, leaving compact browser replay in core."""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_cli_package

lane, output = sys.argv[1:]
if lane != "cli":
    raise ValueError(lane)
root = Path(output)
verify_cli_package.browser(os.environ["CHROME"], ["--no-sandbox"], root / "cli", root / "cli/equivalence")
