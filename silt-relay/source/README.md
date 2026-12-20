# Silt Relay

An original first-person microgame: tune three relays in a submerged research
station, then return via the service lift. All geometry, art, effects and tones
are generated from the source; no external assets or network calls. Playable
with the keyboard or on-screen touch controls.

Water starts rising after 90 seconds. Wading slows movement, and deep water
uses your air supply. Gold tiles on the station plan mark raised platforms
where you can recover. Running out of air ends the run; restart is immediate.

The Rust core owns movement, wall collision, relay state and the exit. It is
compiled to WebAssembly with stable Rust. JavaScript draws the ray-cast view,
handles browser input and synthesises the sound. This spike does not claim an
emitted-JavaScript Vetch or a Lean-checked game build.

Run `bash source/build.sh`, then serve the demo directory with any static HTTP server.
