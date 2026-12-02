# A fifteen-phase rational cover

Status: the exact rational checker and the focused Lean build passed.
The complete transport to ordinary planar point sets and both original
quantifier directions for 169<=N<=256 are kernel-checked. This is a partial
result; the unrestricted original problem remains open in this repository.

There are 1,366 maximal proper partial two-colourings of the coordinate cycle
C15. The cover in `cover.json` assigns nonnegative rational weights to 690
binary words. Every maximal row has compatible words of weight exactly one.
The rows of occupied lengths 8, 10, 12 and 14 use disjoint groups of words,
whose respective total weights are 15/4, 63, 175/2 and 15.

Oppositely separated rows have disjoint compatible-word sets. Completing a
proper partial row to a maximal one preserves opposite separation. It follows
that every separated row family has cardinality at most

    floor(15/4) + 63 + floor(175/2) + 15 = 168.

The desired coherent capacity is 160; the cover alone falls short by eight.
The verified retiming and geometry transport gives an angle at least 7*pi/8
among any 169 distinct planar points and proves the original formula for
169<=N<=256. It leaves N=161,...,168 and the general family B open. No general
position or convex-position hypothesis is added. Sharpness uses the existing
attributed all-cardinality epsilon construction, without assuming attainment
of the global extremum.

`scripts/check_fifteen_phase_cover.py` independently enumerates maximal rows
by locally constrained three-symbol prefixes, checks all rational row weights
and group separation, and verifies a dual certificate for the exact fractional
cover optimum 677/4. The optimization package is absent from the checker.
The dual certifies the relaxed cover optimization, not a sharp row capacity.

`scripts/generate_fifteen_phase_cover.py` uses the preserved rational data to
generate Lean data, sparse supports and the catalog-extension obligations.
The generator is not trusted by the kernel. `FifteenPhaseMaximal` checks the
completion of every proper partial row; the explicit catalog lookup supplies
only a witness. `FifteenPhaseSparseCover` verifies 6,120 listed incidences,
including compatibility, group identity, and support weight, before proving
the disjoint-support budget. Unlisted compatible words are not required by
this proof. All these declarations and the geometric transport actually built.

The top-level declarations are
`JSP000404Research.original_problem_169_through_256` and
`JSP000404Research.geometric_alpha_eq_169_through_256`. Each reports only
`propext`, `Classical.choice`, and `Quot.sound`. The imported research closure
audit passed for all 1,264 declarations in 70 modules, including private
declarations and their transitive axiom dependencies. The audit and
reproducibility metadata are recorded alongside this certificate.

Discovery used a floating-point LP only to propose rational coefficients;
both primal and dual feasibility and equality were subsequently checked with
exact rational arithmetic. The exploratory program is retained locally in
`artifacts/exact_orbit_cover_20261202.py`.

With the pinned toolchain and dependencies, reproduce the accepted checks:

```text
python -B scripts/check_fifteen_phase_cover.py
lake build JSP000404Research.OriginalFifteenPartialResult
lake env lean -M8192 verification/fifteen-phase-cover-20261202/FifteenAxiomAudit.lean
lake build JSP000404Research
```

`verification.json` records normalized source hashes, dependency pins, the
three successful log hashes, and the audited declarations. The compressed
logs preserve the actual checks. The umbrella build passed 10,245 jobs;
the prior full umbrella audit remains applicable to its unchanged modules,
and the new imported closure is audited separately here.
