# All-phase obstruction to the six idle-height rules

2026-12-02. Exact finite research counterexample, independently checked with
standard-library integer arithmetic. Not a Lean theorem and not a counterexample
to JSP-000404. Euclidean realizability is not asserted.

`witness.json` gives nineteen wires of half-period nine. The 171 pair times
satisfy all 969 ordered-triangle conditions. The independent checker reconstructs
an adjacent-swap reversal, checks that each pair crosses once, and checks the
opposite-movement delay including the reflected seam.

For each of the nine collapse phases, fix active-wire colours by their movement
at the middle phase. For idle wires, compute longest-chain heights from the
inversion poset of the five-phase window. Heights are at most four. Try every
choice of two of the four heights for colour one, giving the six prescribed
height rules in `MIDDLE_PHASE_COLOURING_RESEARCH.md`.

**Every one of the 54 choices fails.** `independent-check.json` records a bad
monochromatic triangle for each choice. The checker obtains the initial and
terminal permutations from actual adjacent swaps, computes heights from their
inversions, and checks contracted triangle inequalities directly. It does not
import the discovery code or its `bad_triples` formula.

The subsequent stronger check also allows any of the sixteen binary assignments
to the four heights, without requiring exactly two colour-one heights. All 144
phase/assignment combinations fail too; each has an explicit bad monochromatic
triangle in `all_uniform_failures`. Thus merely removing the two-versus-two
restriction does not repair the selection rule on this witness.

For a short illustration, at collapse phase 3 the active vertices 0, 4, 8,
and 13 have colour zero, while active vertex 12 has colour one. Idle vertices
1 and 9 have height one, and idle vertex 10 has height two. The bad triples
(0,1,4) and (8,10,13) force both heights one and two to colour one. The bad
triple (9,10,12) then becomes monochromatic. Their original pair-time triples
are (5,2,2), (5,2,2), and (5,3,3); after contraction they are (0,-1,-1),
(0,-1,-1), and (0,0,0), each violating the required middle separation two.
Arbitrary idle colours avoid identifying the colours of vertices 1 and 9.

This refutes the universal assertion that some phase always admits one of those
six canonical height colourings. It does not refute unrestricted collapse:
explicit valid colourings survive at phases 3, 4, 7, and 8, even when the active
middle-phase colours are fixed. Each positive witness is checked against every
contracted triangle. The obstacle is the uniform colour prescribed to each
entire idle height level, not a demonstrated obstruction to arbitrary idle
vertex colours. The original period-nine cardinality bound is twenty, so the
nineteen-wire witness also does not violate that bound.

Reproduce from the project directory:

```
python -B scripts/check_idle_height_obstruction.py
```

The discovery was a directed multistep deletion/reinsertion search starting
from the earlier nineteen-wire clock, rather than another fixed-source
neighbourhood enumeration. Seed 20261202 found this witness after 138 distinct
checked clocks and five exchange steps. The exploratory script is retained in
`artifacts/search_idle_height_exchange_20261202.py`; its search dependencies
are historical local artifacts. Rechecking the preserved witness requires only
the committed independent checker and JSON, not those discovery dependencies.
