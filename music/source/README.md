# Tab audio

`tab_audio.rs` implements the visualizer's capture rules and controls. Its
capture and audio APIs come from the media and Web Audio modules in
`js-dom`. The app does not declare host functions or own a browser manifest.
`tab-audio` names the demo's build profile, not a browser API.

Use Vetch [2dd6250a](https://github.com/jonathanKingston/vetch/commit/2dd6250adec61ad825e84a2ced4246bdae4a8714).
With its pinned Charon, build `llbc-emit-js` and `browser-host-bindgen`
and set `CHARON` and `VETCH_EMITTER` to the executable paths.
From the Pages checkout:

```sh
python3 /path/to/vetch/tools/build_demo.py music/source/tab_audio.rs music/tab-audio-core.mjs \
  --web-profile tab-audio --browser-output music/tab-audio-host.mjs
```

Add `--check` to verify both generated JavaScript files without rewriting them.
