# Independent statement review of the eleven-phase chain

Reviewed 2026-11-10 by the catalog subagent, independently of the author of
`ElevenPhaseCapacity` and `OriginalEightyCases`. This is a read-only mathematical
and source-correspondence review. It is not a substitute for the focused build
and imported-closure axiom audit being run by the parent agent. No build was
launched during this review and no proof source was edited.

## Result

No missing hypothesis, omitted cardinality case, incorrect constant, circular
dependency, or mismatch with `OriginalLowerBound` was identified in the inspected
chain. The result is the unconditional original lower bound through eighty
points, conditional only on successful kernel checking of the actual final
sources. It does not establish the original second branch for n >= 6.

## Geometry and scaling

`PlanarElevenPhaseThreshold.planar_card_le_forty_of_strict_angles` starts with
an arbitrary finite type and an injective map into `EuclideanSpace R (Fin 2)`.
Its only geometric premise is the strict ordinary unoriented angle cap
`angle (p a) (p b) (p c) < 5*pi/6` for pairwise distinct indices.

The existing finite-slack theorem gives `lambda > pi - 5*pi/6 = pi/6` and
`AngleCap p lambda`, where `AngleCap` is the universal bound `angle <= pi-lambda`.
Thus `width = pi/lambda` is positive and strictly below 6. There is no assumption
that a global geometric extremum is attained: only a finite maximum over the
angles of the particular configuration is used. The added zero in that finite
maximum also covers a configuration without distinct triples.

The width theorem explicitly discharges cardinalities 0, 1 and 2. For at least
three points it uses the existing generic projection order and actual forward
polar lift. Local ray injectivity follows from the positive global angle cap;
it is not imposed as a general-position hypothesis. In particular, a collinear
triple would contain a straight angle and is already incompatible with that
cap. Coincident directions of disjoint pairs are not excluded by a new premise.

`OrderedElevenPhase.card_le_forty_of_winding` scales the original values by
`6/width`. The source strict period is exactly `(11+1)/2 = 6`. The imported
one/two-turn simple-cycle theorem is supplied by the actual projection curves,
not assumed in the final planar theorem.

`CyclicHalfGrid.exists_half_grid_retiming` provides integral doubled times with
period 11. For a winding-one cycle, integrality changes `2*delay < 12` to
`2*delay <= 11`; for a winding-two cycle, `delay < 12` gives `delay <= 11`.
These are the inequalities used in its potential construction. No arbitrary
rounding of individual pair times is substituted for this global potential.

## Local rows and triple coherence

Consecutive doubled delays and their closing condition give the complete local
conditions `span <= 11`, `same-sign span <= 9`, and `different-sign gap >= 2`.
They include repeated incident-event arguments and zero time differences.

`ElevenPhaseRows` establishes both consistency of event bits at equal residues
and inequality of bits at adjacent residues. It retains every original
incident event in the partial row. Residues use integer Euclidean remainder;
the quotient-parity identities in `ElevenPhaseOrder` hold for all integer times,
including negative ones. The period 11 is odd, as required by the parity
conversion between event bits, residue parity and `phaseBefore`.

The order premise in `ElevenPhaseSchedule` is genuine middle-pair betweenness
of the times for each increasing original triple. `OrderedElevenPhase` derives
it by monotonicity on the sorted incident wires from the original geometric
direction betweenness. Weak inequalities deliberately allow coincidences after
retiming. The opposite signs at the middle vertex supply separation of the two
outer pair times, and the equal signs at the end vertices supply both <= 9
bounds used in the modular-order lemma.

All six labelings of a distinct triple are covered by the sorting and adjacent
swap argument. Swapping a pair complements its comparison bit, using symmetric
pair times and the original linear order. The final `Coherent` predicate ranges
over every ordered triple of distinct vertices. Thus it is stronger than an
unchecked choice of an order for just one labeling.

Completing partial rows preserves their occupied event values. Consequently
`before` at every actual pair event, the shared-opposite-bit condition, and
triple coherence survive completion. Separation then proves the catalog code
injective. The selected catalog set therefore has exactly the original vertex
cardinality; no multiplicity is silently discarded before the packing argument.

The counting theorem assumes only disjoint supports and at least 41 selected
rows. Its saturation conclusions are supplied to the explicit finite packing
refutation. The statement does not assume the desired cardinality bound.

## Original formula and interval endpoints

`OriginalLowerBound N` quantifies over every injection `Fin N -> Plane` and
requires three pairwise distinct indices whose ordinary angle is at least
the pinned Sendov formula `Jsp404.alphaN N`.

For 41 <= N <= 64, `Nat.clog 2 N - 1 = 5`; the first-branch cutoff is
`2^5 + 2^(5-2) = 40`, so the original second branch is exactly
`(1-1/6)*pi = 5*pi/6`. The strict-cap capacity forty therefore proves every
case in that entire closed interval, including both endpoints.

For 65 <= N <= 80, the index is 6 and the first-branch cutoff is
`2^6 + 2^(6-2) = 80`. The existing unconditional first-branch theorem gives
`(1-2/13)*pi = 11*pi/13`, including N=80. The earlier theorem covers 3 <= N <= 40.
The three intervals cover exactly all 3 <= N <= 80 without a gap. N=81 is
outside this result and remains in the next second branch.

## Generator and documentation observation

An in-memory replay of `generate_eleven_phase_bridges.py` matched all five
current generated files exactly: Order, Rows, Schedule, OrderedElevenPhase and
PlanarElevenPhaseThreshold. No files were regenerated in this check.

The `ElevenPhaseOrder` module comment still says "modulo nine". The generator
changes "nine phases" and "nine-phase" but not this standalone phrase, so it
reproduces that comment typo. All relevant definitions and theorem constants
in the file are 11 (with complementary bound 9); this is a documentation issue,
not a mathematical or generated-source mismatch.
