# Testing the Rust-to-JS skill

An agent trial at [`b92b024a`](https://github.com/jonathanKingston/vetch/tree/b92b024a7d928f62846d7a80a4953e84e3276c0c)
compared the default emitter with and without the
[compile skill](https://github.com/jonathanKingston/vetch/blob/b92b024a7d928f62846d7a80a4953e84e3276c0c/.claude/skills/compile-rust-to-js/SKILL.md) against direct JS.
All nine submissions passed. The clearest difference was how agents tested
their work before handing it over.

| Three tasks per approach | Browser cases | First build succeeded | Agent compared with native Rust | Median agent time |
| --- | ---: | ---: | ---: | ---: |
| Rust with skill | 266/266 | 3/3 | 3/3 | 104.6 s |
| Rust with docs only | 266/266 | 2/3 | 0/3 | 83.7 s |
| Direct JS | 266/266 | — | — | 33.3 s |

One docs-only build failed on `u32::MAX`. A local literal constant fixed it.
The evaluator independently rebuilt all six Rust submissions, matched the
generated JS byte for byte and ran the same cases against native Rust.
In a separate maintenance trial each approach passed 149/149 ledger cases
after adding an expedited shipping fee of 3 per started group of 16 units
(79 regression cases and 70 new ones).

## How to repeat the comparison

1. Pin the revision above. Use fresh Codex CLI 0.177.4 sessions for each trial
   (GPT-6.3 Astra, medium reasoning, 300 seconds and 36 tool actions each).
   Freeze the contracts and independent oracles first. Shuffle the nine
   starts with Python 3.12's `Random(387642).shuffle`. List frame, stock and
   log in order, each with approaches in table order. Score by anonymous
   label. The seed controls ordering only.
2. Give both Rust groups identical snapshots without Git history or the
   README skill pointer, a warm compiler and `tools/compile_crate.sh`.
   Have one read the skill first and remove the skill from the other.
   Allow JS for browser adaptation. Start direct JS in an empty directory.
3. Require a synchronous ES module export `run(input)`. Compare exact
   outputs and check input preservation in Chromium 149, then reverse case order.
   Use 97 chunked UTF-8 log cases (31-byte limit, CRLF, malformed input and
   recovery), 79 checked u32 stock traces (reserve, release, ship and roll
   back rejected rows) and 90 byte-stuffed CRC-16/X-25 frames (escape
   0x7d and 0x7e in payload and little-endian checksum). Use strict UTF-8
   decoding, arbitrary-precision ledger arithmetic and a bitwise CRC as
   references. Check that ASCII `123456789` gives `0x906e` before escaping.

This protocol supports a new trial. The original test vectors are omitted.
One generation per task and approach cannot establish a correctness
advantage. Timing includes self-selected tests on a shared machine.
These tasks fit the supported subset and produced no proof certificates.
