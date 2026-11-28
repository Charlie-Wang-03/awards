# Exact one-wire insertion check

Run `python -B scripts/check_single_wire_extension.py` from the project root.
The checker uses only the standard library and reads the already committed
seventeen-wire source in `../critical-clock-core-20261105/witnesses.json`.

It verifies exactly three unconstrained extension types and the absence of
all 162 extensions forcing a specified old five-clique into the unique good
window. A separate exhaustive test compares the DP with direct triangle
conditions for 40 old three-wire clocks, four initial slots each, and 125
new crossing-time vectors per case. `exact-check.json` records all results
and the exact source hash.

The DP characterization and simultaneous-refinement proof are in
`../../SINGLE_WIRE_INSERTION_RESEARCH.md`. This is an exact finite research
check and a written mathematical lemma, not a Lean-certified solution of
the original problem or of the all-period window-selection conjecture.

2026-11-28 extension: the checker also replays all twenty insertion slots of
the nineteen-wire witness under `../five-window-obstruction-20261128/` and
finds zero extensions. The refreshed JSON includes these counts. The earlier
maximality-based good-window proposal is therefore excluded.
