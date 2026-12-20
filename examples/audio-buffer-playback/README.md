# AudioBuffer playback
The Sound player, music mixer, and sequencer all create a one-shot buffer
source, assign its buffer, connect it, and schedule playback. This local
smoke example runs that shared browser path from safe Rust using a short
silent buffer. It starts only when the button is pressed and closes the audio
context when playback ends.

With pinned build tools (`CHARON`, `VETCH_EMITTER`), run:
```sh
mkdir -p target/audio-buffer-site
cp examples/audio-buffer-playback/test.html target/audio-buffer-site/
python3 tools/build_demo.py examples/audio-buffer-playback/playback.rs \
  target/audio-buffer-site/audio-buffer-core.mjs --web-profile audio-buffer \
  --browser-output target/audio-buffer-site/audio-buffer-host.mjs
python3 -m http.server --bind 127.0.0.1 --directory target/audio-buffer-site 8000
```

Open `http://127.0.0.1:8000/test.html`, click **Play silent buffer**, and
look for **AUDIO BUFFER PASS**. This profile does not load external data,
decode files, expose PCM arrays, or add shared-IR or Lean coverage.

The click handler is a page-lifetime fixture. It does not expose remount or
detach; playback removes the per-source ended listener and closes the context.
This fixture uses a fixed buffer and valid, nonnegative times. A synchronous
native source-start failure is not signalled by this preview’s void start ABI.
