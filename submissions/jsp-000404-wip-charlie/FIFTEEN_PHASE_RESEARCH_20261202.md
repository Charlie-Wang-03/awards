# Fifteen-phase capacity and the remaining eight-point gap

The kernel-checked partial result proves the original formula for
169<=N<=256. All N from 3 through 160, all of family A, and the attributed
all-N epsilon construction remain available. The first unresolved original
cardinalities are still 161 through 168. Nothing here closes general family B.

## Completed argument

A strict cap below 7*pi/8 on a finite injective planar configuration gives,
by the existing projection, winding and half-grid retiming results, a shared
integer event clock of period 15 and opposite-sign separation at least two.
The verified local-time bridge assigns each wire a proper partial two-colour
row on C15, retaining every original event. Distinct wires are opposite at
their shared event.

Every partial row has a maximal extension: choose one of maximum occupied
cardinality among its finitely many valid extensions. The catalog includes
all 1,366 possible maximal rows; its completeness, including the proposed
lookup index, was checked in the kernel. Extension preserves all original
opposite events and hence injectivity of the catalog assignment.

The positive-word cover uses 690 words. Sparse supports list 6,120 incidences;
Lean checks that every listed word is compatible, belongs to the row's group,
and gives total integer weight 120 for each row. Two opposite rows cannot
share a compatible word. The four groups have total weights 450, 7560, 10500,
1800. Finite disjoint-union sums and integer rounding therefore give

    N <= 3 + 63 + 87 + 15 = 168.

Contraposition yields an ordinary angle at least 7*pi/8 for any 169 distinct
points. The original target formula equals 7*pi/8 for 169<=N<=256. Combining
the lower bound with the existing all-N epsilon construction gives both
original quantifier directions and equality with the genuine geometric
infimum. No minimum-attainment assumption is used.

`verification/fifteen-phase-cover-20261202/` preserves the exact cover,
independent arithmetic check, build evidence and axiom audit. The fractional
cover optimum 677/4 also has an independently checked dual; dual optimality
is not required by the Lean proof of the integer bound 168.

## Next hypotheses and exact exploratory evidence

The attributed three-root binary construction has an exact 160-wire clock.
Its maximal-row occupied lengths have counts 3, 57, 85, 15 at lengths
8, 10, 12, 14. These are possible targets for separate coherent group bounds;
the middle bounds 57 and 85 are not proved. The six full-size variants of the
third root's five phase levels all give the same histogram and no ambiguity
in occupied-length group. Forty-four structured subclocks did not violate
the proposed separate bounds either. These are finite tests, not a theorem.

An exploratory solver asks for 86 selected length-12 rows. The weighted
support budget finds candidates quickly, unlike the initial pairwise-only
search. Triple-domain propagation rejects some candidates which single-pass
pair projections do not reject. Three learned orbits give 150 exclusions on
5-, 7-, and 8-row sets. A further 120-second run timed out without resolving
the target. A separate length-10 target of 58 learned 240 projected exclusions
on 3-, 4-, and 5-row sets, then timed out. No UNSAT or universal group result
is claimed; none of these solver clauses enters the completed Lean chain.

Local replay inputs and programs are under ignored `artifacts/`:
`fifteen_group_cegis_20261202.py`, `fifteen_phase_gac_20261202.py`,
`fifteen_sharp_clock_20261202.py`, `fifteen_sharp_variants_20261202.py`,
`fifteen_subclock_groups_20261202.py`, and their dated JSON outputs. A future
certificate approach must certify every added obstruction and actual
coherence transport, as in C13, before using any solver outcome as a proof.

The subsequent [hole-profile investigation](HOLE_PROFILE_RESEARCH_20261202.md)
identifies a general binomial candidate explaining the sharp histograms,
checks 94 retained clocks against it, and preserves independent C9/C11
three-hole certificates. This remains a possible route to the general theorem,
not a proved general inequality. The later C15 all-triangle searches are
recorded there; both stronger middle-group targets remain unresolved.
