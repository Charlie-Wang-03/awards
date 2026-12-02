# Independently verified C15 three-hole bound 85

This finite certificate excludes a coherent family of 86 distinct maximal
three-hole rows of C15. The entire argument has passed the standard-library
checker, including geometric premises, conditional integer duals, symmetry,
the weighted missing-word counter, and the final RUP proof. **Its complete
geometric interpretation has not yet been checked by Lean.** No new original
interval is claimed here, and the general hole-profile conjecture stays open.

Every larger coherent family contains a coherent 86-row subfamily, so the
finite statement is a bound of 85, conditional only on the stated finite
shared-phase/coherence model. It is not conditional on the conjectured bound.

## Conditional deductions

Assume a family of exactly 86 catalog rows exists. At each step, fix two rows
and one of their possible shared phases. A third row is absent if no choice
of its two other phases completes a coherent triangle. With these zeros and
the two fixed ones, add valid packing/core inequalities with nonnegative
integer weights. If a coordinate has residual coefficient r, its contribution
is at most r times its upper endpoint when r >= 0, and r times its lower
endpoint otherwise. The saved bound is strictly below 86 times the scale.

Exclude a pair only after checking every possible shared phase. Each exclusion
is explicitly conditional on the assumed 86-row family. Propagate it through
the 60 row symmetries, whose coherence preservation is checked on all abstract
phase triangles. Later duals may use earlier exclusions, never later ones.
The same dual rule also excludes four row orbits under the same assumption.

The three stages contain 743 pair-orbit deductions, four row-orbit deductions,
and 2,929 checked integer bounds. Stage 3 also adds 100 full-word packing
inequalities. The checker verifies all 7,550 original base inequalities,
including each geometric forbidden core by exhaustive phase propagation.
No LP or SAT solver is imported by the verifier.

The retained CNF has 21,676 variables and 88,824 clauses. Its weighted cover
has row unit 12 and missing-weight budget 18 at target 86. The trimmed proof
has 45,495 RUP additions and 5,511,261 unit-propagation hints, ending in the
empty clause. The counter clauses are regenerated and compared exactly.

## Reproduce

Run from the submission directory:

```text
python -B scripts/check_pair_phase_capacity.py verification/fifteen-three-hole-20261202/stage3.json.gz --cnf verification/fifteen-three-hole-20261202/capacity.cnf.gz --lrat verification/fifteen-three-hole-20261202/capacity.lrat.gz --cover verification/fifteen-phase-cover-20261202/cover.json
python -B scripts/restore_fifteen_three_hole.py
```

The second command hash-checks the archive and regenerates the 36,078-clause
subset needed by the importable Lean propositional refutation, together with
the original clause-ID map. This transformation is not itself a proof checker.
The subset's RUP proof has also been independently replayed.

`IntegerDualBound.weighted_upper_bound` is kernel-checked with standard three
axioms. `FifteenPhaseSAT.three_hole_refutation` has passed complete kernel
reconstruction with only `propext`. The C15 order/coherence/extension and
projected-third interfaces, abstract phase symmetries, and the general
weighted counter are also checked. The concrete conditional-dual interpretation
is still a separate verification obligation; the propositional theorem does
not by itself establish the geometric capacity theorem.
The archive records original research data and solver-produced certificates;
it contains no user-supplied PDF or third-party paper.
