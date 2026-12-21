# City traffic

Draw or erase roads, cycle a signal through unregulated, synchronous and staggered, and see how the queue responds to the arrival rate and green split. Street directions are set by the row and column. The map has no turning lanes or route planner; cars normally continue straight and occasionally turn at available junctions.

Run a signal experiment to compare synchronized and staggered junctions on the same road map and arrival schedule. Both Rust trials start empty, run for 240 ticks, and report exits, peak queue and mean queue without changing the interactive map.

Rust is responsible for traffic updates and experiment policy/metrics. The host is JavaScript and keeps road editing and painting separate. The browser uses direct Wasm; this demo does not expose emitted JS or bytecode builds. Charon extracted the full crate, but the current JS and shared-bytecode frontends rejected its LLBC shape where the kernel exposes and mutates the grid buffers. The nearest next experiment is a bounded pure-cell rule with an explicit grid ABI. Assets are generated from the source in this directory, and the demo uses no external requests, media, or libraries.

Verify with a recent Rust toolchain (with the wasm32-unknown-unknown target) and Node:

```sh
sh build.sh
rustc -O native-test.rs -o native-test
node verify.mjs
node --test experiment.test.mjs
```

The test compares full state hashes for six deterministic 220-tick sequences across native Rust and Wasm. It also checks bounds, vehicle occupancy and queued counts. These are tests, not a proof.
