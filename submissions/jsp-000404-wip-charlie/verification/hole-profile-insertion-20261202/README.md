# Row-constrained one-wire insertion experiments

These are finite attempts to refute the stronger binomial hole-profile
conjecture. No universal profile bound or new original-problem interval follows.
The saved clocks are abstract coherent clocks; no planar realization is claimed.

The standard-library script is `scripts/check_hole_profile_insertion.py`.
It builds on the documented exact insertion automaton in
`SINGLE_WIRE_INSERTION_RESEARCH.md`. For each automaton state it carries a bitset
of possible maximal rows of one prescribed hole count. At an active transition,
the candidate new row must contain the appropriate untwisted sign, and each
crossed old row must contain the opposite sign. Idle transitions impose no row
constraint. Unions merge alternative paths; intersections impose each transition
filter. Thus, by induction on layers, a bit is present exactly when a compatible
partial path with that candidate row exists. Removing already used row codes is
valid because identical maximal rows cannot have an opposite-sign shared event.

The endpoint and seam conditions are unchanged. Path reconstruction retains
the selected candidate bit at every predecessor. Every reconstructed clock is
then independently checked against **all** ordered triangle conditions and every
row's prescribed pair event. This algorithm and its argument are not Lean
formalized.

Replay from the project directory:

```text
python -B scripts/check_hole_profile_insertion.py --regression
python -B scripts/check_hole_profile_insertion.py --verify-retained
```

The regression compares candidate-row reachability with exhaustive crossing-time
and row enumeration for 120 cases: period five, all compatible two-row choices
in catalog order, every valid old phase, and all three insertion slots. It is a
regression check, not a universal proof of the implementation.

The retained verifier checks each catalog row's local maximality, all pair events
and all triangles of each saved final clock, and recomputes that the initial
sharp subgroup admits no additional row in the same group with its old row
codes and pair times fixed. It does not independently reconstruct the entire
random search history or certify global nonextendibility under retiming.

| Period | Holes | Target to refute | Final size | Search-reported distinct clocks |
| --- | --- | --- | --- | --- |
| 13 | 3 | 51 | 50 | 576 |
| 15 | 3 | 86 | 85 | 86 |
| 15 | 5 | 58 | 57 | 413 |

The searches used seed 20261211 and removed one to three wires before rebuilding
with randomly sampled feasible row/path choices. Sampling is not asserted to
be uniform. The finite runs found no counterexample. Starting sharp subgroups
are from the existing attributed three-root construction, not a new construction.
