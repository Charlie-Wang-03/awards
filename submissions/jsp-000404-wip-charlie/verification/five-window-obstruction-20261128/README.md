# Five-window obstruction evidence

Run `python -B scripts/check_five_window_obstruction.py` from the project root.
The mathematical scope and universal path-bound argument are in
`../../FIVE_WINDOW_OBSTRUCTION.md`.

- `witness.json`: eighteen-wire clock and explicit window chains.
- `retiming-bounds.json`: root-zero event bounds and nine universal six-cliques.
- `nineteen-wire.json`: larger clock and insertion-DP extension counts.
- `canonical-retiming.json`: one feasible canonical potential and its constraints.
- `retiming-probe.json`: preliminary sampling, superseded by the universal bounds.
- `extension-check.json`: three single-wire extension types of the eighteen-wire clock.
- `collapse-check.json`: explicit successful collapse colourings, independently
  checked on every monochromatic triple. Negative search entries are exploratory.
- `minimum-phase.json`: nine-wire counterexample to choosing the unique phase
  with fewest events or fewest active wires; its bad K5 is checked exactly.

No Lean certificate or planar realization is claimed. All-retiming refers to
integer times, period nine, and the checker's fixed cyclic incident orders.
