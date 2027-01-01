# Vetch dashboard

When verified changes affect proof coverage, supported Rust, parity, size or timing, follow [the dashboard guide](tools/dashboard/README.md). Append a dated snapshot from the exact public main run once its evidence is available. Keep prior snapshots intact. Update the narrative changelog for user-visible changes and keep experimental work separate.

Regenerate and review the five site files with `python3 tools/dashboard/render.py --check` and `python3 tools/dashboard/test_dashboard.py`. Never hand-edit a metric, reuse a result for another revision, or commit raw CI archives. Keep existing compiler, proof and site gates in force.
