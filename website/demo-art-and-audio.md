# Glitch and audio demos

- **Glitch art**: the Rust row-plan kernel has emitted JavaScript, direct Wasm and
  one bytecode program for the JS and Wasm interpreters. Image decoding,
  compositing and PNG export are browser code. The source and per-asset build
  receipt are in [glitch/](glitch/).
- **Sequencer**: its Rust timing kernel has the same four build formats. Browser
  code handles scheduling, volume, effects and local sample management. The
  shared-bytecode compiler and interpreters are experimental; see [the Vetch
  bytecode PR](https://github.com/jonathanKingston/vetch/pull/328). The printed
  numbers cover the timing artifacts only, not audio or the page.
- **Visualizer**: opens audio files locally, displays a shared timeline and
  exports an edited mix. It does not perform source separation and has no
  bundled session or user audio.

The sampled guitar sources are CC0: [FreePats note recordings](sequencer/guitar/SOURCE.txt)
and [Julian-br’s continuous GuitarJam performance](sequencer/guitar/TAKE-SOURCE.txt).
The third bundled WAV, [the physical string model](sequencer/string-bank.rs),
is synthesized from code. Application code is covered by [AGPL-3.0-or-later](LICENSE.txt).
There are no bundled user recordings or song excerpts.
