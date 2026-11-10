# Coherent eleven-phase capacity

Research continuation, 2026-11-10. The assembled original-point chain passes
the focused kernel build and its imported-closure audit: 87 research modules,
1,489 declarations, and zero unexpected axioms. The paused starting checkpoint
is `b100a0967ccb6b26207026669ff99c7c8ff0b528`. Reproduction evidence is in
`verification/eleven-phase-threshold-20261110/`.

## Finite model and completion

A row is a partial Boolean assignment to the vertices of the eleven-cycle.
Adjacent occupied vertices must have opposite bits. A shared event for two
rows prescribes opposite bits at one coordinate. For every triple, the three
shared event coordinates and their comparison bits satisfy `OrderedPhases`.
This is the `Coherent` hypothesis, retained by the geometric retiming bridge.

Extend each row to a maximal valid partial assignment. The catalog consists
of 198 such assignments. Extension preserves both bits at every shared event,
so it preserves pair separation and all three comparison bits in every
coherence relation. In particular, extension does not require choosing new
shared phases. Distinct original rows map to distinct catalog entries because
their prescribed opposite bits cannot occur in a single row.

## Disjoint weighted supports

The explicit cover has 132 binary words. A row covers a word exactly when
the word extends all its occupied bits. Each row covers weight 12, and the
total cover weight is 506. Supports of separated rows are disjoint.

Let M be the number of chosen rows and suppose M >= 41. The uncovered weight
is 506 - 12 M <= 14. The four word groups have sizes and weights:

| Group | Size | Weight per word |
| --- | ---: | ---: |
| Low | 22 | 2 |
| Medium | 66 | 3 |
| High | 22 | 6 |
| Special | 22 | 6 |

Only the 22 designated long rows cover low words; each such row covers six.
If L is the number of selected long rows, then the number of missing low
words is 22 - 6 L. Disjointness gives L <= 3. The weight budget implies
2 (22 - 6 L) <= 14 and hence L >= 3. Thus L = 3, four low words are missing,
and their weight is eight.

Each catalog row covers either zero or two special words. The number of
missing special words is therefore even. Since their total missing weight
is at most six, none can be missing. If m and h denote the missing medium
and high counts, respectively, then 3 m + 6 h <= 6. Consequently m <= 2,
h <= 1, and either m = 0 or h = 0.

`ElevenPhaseCounting.saturation_counts` establishes these facts from pairwise
disjoint supports and M >= 41. `ElevenPhaseCountTransport` translates the
group counts to the prefix counters used by the propositional certificate.

## Finite obstruction and its semantics

The CNF encodes selection of catalog rows, conflicts of nonseparated pairs,
the counts just derived, and exclusion of 88 explicit incoherent row sets.
There are 66 sets of three rows and 22 sets of five rows. The three-row sets
have no compatible triple of shared phases. In each five-row set, the three
triangles sharing a fixed pair impose incompatible possible phases for that
pair. `ElevenPhaseCores` and `ElevenPhaseCoreLemmas` certify these exclusions.

Every CNF obstruction list contains a certified core. Selecting the whole
list would give distinct original vertices for that core, because its
catalog indices are distinct. Their shared phases and coherence would then
contradict its certified exclusion. This is proved in
`ElevenPhaseObstructionSets.selected_avoids_obstructionSets`.

The concrete CNF contains 3,915 clauses over 616 variables. Its trimmed
RUP-only LRAT contains 3,838 additions. `ElevenPhaseLRAT` converts the
certificate to an ordinary Lean proof; `ElevenPhaseCNFModel` checks equality
with the structurally defined formula. The semantics, prefix counters and
valuation modules construct a satisfying valuation from the hypothesized
selection and counts. `packing_contradiction_of_counts` contradicts the
verified unsatisfiability. Solver output alone is never a premise.

## Connection to ordinary points and exact scope

The geometric chain is `ElevenPhaseCapacity` -> `ElevenPhaseRows` ->
`ElevenPhaseSchedule` -> `OrderedElevenPhase` -> `PlanarElevenPhaseThreshold`.
It retains every incident event value, pair separation and triple order
under integer retiming modulo eleven. The existing projection-curve and
winding proof supplies the retiming for every finite injective planar
configuration with all angles strictly below 5*pi/6. The conclusion
is cardinality at most forty, with no extra geometric or generic-position
hypothesis in the exported theorem.

`OriginalEightyCases` then combines this result with the already proved first
branch and smaller cases. Its proved scope is every 3 <= N <= 80. The
arbitrary-cardinality second branch, starting at n=6 (original N=81), is a
separate unresolved obligation. The successful eleven-phase build does
not prove `OriginalProblem` or qualify as a complete prize submission.

The upstream contribution and verification documents were re-read on
2026-11-10: only complete original solutions qualify, Lean submissions must
include mathematical proof evidence, and the exact statement, fixed proof
commit, dependencies and transitive axioms must be checked. JSP-000404 did
not occur in the current MathDB pilot register. References:
[contribution requirements](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md),
[verification](https://github.com/TheJustinSunPrize/awards/blob/main/docs/verification.md),
[pilot register](https://github.com/TheJustinSunPrize/awards/blob/main/problems/mathdb-pilot.md).
