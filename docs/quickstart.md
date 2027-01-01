# Compile your own crate

The shared compiler produces `crate.mjs`, `crate.d.mts` and the extracted
`crate.llbc`. For the example below the module is self-contained. The setup
commands target Linux x86-64. On macOS use the pinned Aeneas bundle
for your architecture from the [same release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.28-f06cd91).

### 1. Install the pinned tools (once)

```sh
git clone https://github.com/jonathanKingston/vetch
cd vetch

# Rust: the nightly that Charon is built against
rustup toolchain install nightly-2026-11-25 --profile minimal \
  --component rustc-dev --component rust-src --component llvm-tools

# Lean 4.36.0 (elan reads ./lean-toolchain)
elan toolchain install leanprover/lean4:v4.38.0-rc2

# Charon and Aeneas: the pinned release bundle
mkdir -p ../aeneas-bundle
curl -L https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.28-f06cd91/aeneas-linux-x86_64.tar.gz \
  | tar -xz -C ../aeneas-bundle
```

Python 3 selects the Cargo package. Node 20 or later runs this output.
Ordinary compilation skips Lean and Chromium. Install Lean and the Aeneas
Lean dependencies for the optional certificate workflow. See [CI setup](ci.md#reproduce-on-linux-x86-64) for those and
the npm and browser checks.

### 2. Compile the example

[`examples/quickstart`](../examples/quickstart) is a small crate with a record, an
enum with a payload, a `&mut self` method, a loop and `checked_add`:

```sh
bash tools/compile_crate.sh ../aeneas-bundle \
  examples/quickstart examples/quickstart/bindings.json out/quickstart.mjs
node examples/quickstart/check.mjs out/quickstart.mjs
```

The first run builds the emitter. Later builds reuse Cargo's compiled
dependencies. The declarations include the following functions.

```ts
// out/quickstart.d.mts
export function play(p0: number, p1: number): number;
export function clampAdd(p0: number, p1: number, p2: number): number;
```

```js
import { play, clampAdd } from "./out/quickstart.mjs";
play(3, 10);              // 60
clampAdd(0xffffffff, 1, 7); // 7: checked_add returned None
```

`tools/compile_crate.sh` selects this package's library, builds
`llbc-emit-js` with the shared `compact-control` profile, and extracts LLBC
with pinned Charon and overflow checks enabled. The compiler lowers the
selected code to checked Core and prints JavaScript through Oxc. Plain and
certified builds use the same path. The compiler emits its arithmetic helpers
inside the module. A sibling `scalar.mjs` is unnecessary.

### 3. Bindings

For this unhosted library use the [example bindings](../examples/quickstart/bindings.json).

```json
{
  "exports": { "play": "play", "clamp_add": "clampAdd" },
  "imports": {}
}
```

`exports` renames public functions. Unlisted functions keep their Rust names.
Use `"export_only": ["play"]` to expose just that function. The compiler
rejects duplicate exports and a callable export named `then` because dynamic
import would treat the module as a promise. For host calls, the matching
import signatures and reviewed host policy must also be available. See
[the host example](../src/host.rs) and its [project bindings](../bindings.json).
A custom import map alone cannot authorize arbitrary external calls.

### 4. Compile selected functions (optional)

If an unrelated function blocks compilation, use `--start-from` to limit
Charon's extraction to the functions you need and their dependencies.
Rust still checks the whole library. The `export_only` setting alone filters
exports after extraction.

```sh
bash tools/compile_crate.sh --start-from crate::clamp_add ../aeneas-bundle \
  examples/quickstart examples/quickstart/bindings.json out/clamp.mjs
node --input-type=module -e 'import { clampAdd } from "./out/clamp.mjs"; console.log(clampAdd(3, 5, 7))'
```

This prints `7`. Only `clampAdd` appears in the module and its declarations.
Repeat `--start-from` before the bundle path to expose more functions.
Use literal Rust paths such as `crate::play` or `crate::arithmetic::bump`.
Each public function needs a distinct final name. If you set `export_only`,
list exactly those Rust names before renaming.

Selection supports one module level when the embedded source confirms a
public module or a same-name public re-export. Explicit crate-root forms
include `pub use self::operations::twice` and
`pub use crate::operations::{twice}`. A single wildcard import requires
additional evidence that the name cannot be shadowed. Conditional modules,
renamed uses and unsupported attributes can prevent that check.

For a private `mod operations;` with `pub use operations::twice;`,
`--start-from crate::twice` can select the same function as
`--start-from crate::operations::twice`. The compiler checks the public
name in the Cargo extraction and asks Charon for the definition. If you
already have a standalone LLBC file, use the definition path.

`--start-from` permits a whole-crate rename table and applies the entries for
the selected names. Use `export_only` in a normal build when you want
to select after extraction. Every build explicitly picks the package's
library, including in a workspace with other default members. Use a member
directory. `--start-from` and `--certify` cannot be combined.

### 5. Compile an async example

Use Node 24 and Python 3.11 or later for the async checks. The experimental
frontend accepts one closed Rust file. Run this from the repository root
with a fresh output basename.

```sh
python3 tools/compile_async.py ../aeneas-bundle \
  examples/async-proof-spike/controlled.rs out/controlled.mjs
node --input-type=module -e '
  import * as kernel from "./out/controlled.mjs";
  import { afterTimer } from "./examples/async-proof-spike/browser.mjs";
  console.log(await afterTimer(kernel, 10, 41).result);
'
```

The timer wakes an owned receiver, Rust adds one and the result is `42`.
To [try the same receiver in a browser](../examples/async-proof-spike/README.md#try-the-browser-example),
build the demo and serve its seven files locally.

```sh
python3 tools/verify_async.py ../aeneas-bundle --demo out/async-site &&
  python3 -m http.server 8000 --bind 127.0.0.1 --directory out/async-site
```

Open `http://127.0.0.1:8000/` and start the 30-second timer. Cancel it to
observe one receiver drop, one frame drop and zero wakes.

See [async tasks](../examples/async-proof-spike/README.md) for pending polls,
cancellation, fetch, extraction diagnostics and the exact scope of the proofs.

### Using an agent

[`.claude/skills/compile-rust-to-js/SKILL.md`](../.claude/skills/compile-rust-to-js/SKILL.md)
teaches a coding agent the same workflow: the build command, the subset, how
to rewrite rejected code and what the guarantees are. Claude Code loads it
automatically in this repository. To use it elsewhere, copy the folder to
`~/.claude/skills/`.

## Run the demos

Build first (see [ci.md](ci.md)), then serve the
repository:

```sh
npm ci
python3 -m http.server 8000 --bind 127.0.0.1
```

- [Counter](http://127.0.0.1:8000/browser/) and [its browser test](http://127.0.0.1:8000/browser/test.html).
  `src/update.rs` holds the counter. The generated `render` calls two host imports,
  implemented with `d3-format` and a DOM text update.
- [TodoMVC](http://127.0.0.1:8000/browser/todo/). The model, controller, view
  and DOM crate are Rust. `js-dom` is generated from Web IDL and follows web-sys
  names and signatures. See [todo-demo.md](todo-demo.md).
- The streaming Markdown scanner. See [scanner.md](scanner.md).

## Checks and support

The quickstart checks fixed expectations in Node. The [syntax batch](ci.md#fast-development-feedback-and-timings)
also compares real Cargo functions against native Rust. To check a whole
module with Lean, use `--certify` or `--certify=require`. See
[certifying exports](../README.md#certifying-your-exports) for the two policies
and [Rust support](rust-support.md) for supported boundaries and common
refusals.
