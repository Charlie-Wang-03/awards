# Canonical clocks need not admit a proper final core

Run `python -B scripts/check_canonical_proper_core_obstruction.py` from the
project directory. The checker uses only the standard library and the existing
standard-library MIS-certificate checker. No solver result is trusted.

`witness.json` contains an eleven-wire, period-nine coherent clock with a
55-event adjacent-swap refinement. The checker reconstructs all 110 incident
constraints and computes the greatest feasible potential below zero. It checks
the stated result directly. Each relaxation from the all-zero vector remains
an upper bound for every feasible potential below zero; once the vector is
feasible, this proves that it is the greatest one, not just a selected retiming.

The proposed stronger core condition was: delete adjacent pairs of remaining
coordinates, leaving an odd cycle of length at least five; require both signs
of every row to remain independent on this final cycle; then extend every row
to a maximal independent set of that cycle, with one common polarity.

Every such residual cycle has odd gaps in the original cyclic coordinates.
Initially all gaps are one; removing two consecutive vertices merges three
odd gaps, preserving oddness. Conversely, odd gaps allow the intervening even
number of vertices to be paired consecutively. Thus enumerating every odd-gap
subset exhausts this proposed family. Both polarities are checked. None works.

The weaker representation still succeeds: the five-cycle `(0,1,2,7,8)` plus
edges `(3,4)` and `(5,6)` has twenty maximal independent sets and accommodates
all eleven rows. Its negative coordinates need not remain independent on the
residual cycle. The checker verifies explicit distinct codes.

Scope: this refutes the strong condition for **every** canonical zero-upper-bound
clock. It does not refute selecting a different circular starting cut, a different
retiming, or the weaker sign-preserving representation. Planar realizability is
not asserted, and this is not a counterexample to JSP-000404. No Lean result
depends on this computation.

Provenance: retained abstract clock 85 in the local cyclic-retiming collection,
rotated by seven before reconstructing its initial order. The full witness is
self-contained and does not require that exploratory collection to verify.
The earlier critical-root deletion failure used a different normalization;
this example specifically excludes the stronger claim for zero-upper-bound
canonical clocks too.
