# Five-window selection fails, even after integer retiming

2026-11-28. Exact finite research result, with an elementary path-inequality
argument. Not a Lean theorem and not a counterexample to JSP-000404.

The eighteen-wire, period-nine clock in
`verification/five-window-obstruction-20261128/witness.json` has five-window
capacities `[7,6,6,6,6,6,6,6,6]`. Its 153 pair times satisfy every one of the
816 triple constraints. An explicit adjacent-swap refinement reverses the
initial order, crosses each pair once, and has no opposite movements within
distance less than two, including the reflected seam. Its Euclidean
realizability has not been established.

## The stronger obstruction

Fix the cyclic incident event orders in the checker-produced refinement.
For each wire, consecutive incident events a,b give the inequality

    H(a)-H(b) <= 9*seam - 2*opposite,

where `opposite` compares movement signs after reflection at a seam. These
306 inequalities are necessary for any retiming of those incident orders
with period nine and delay two. The old pair times themselves satisfy them.

Normalize H(0)=0, where event 0 is pair (0,1). Every directed path from a to b
with cost c proves H(a)-H(b)<=c by summing its edge inequalities. The checker
computes finite path bounds U(a) from a to 0 and -L(a) from 0 to a. Thus every
feasible retiming satisfies L(a)<=H(a)<=U(a). This is a universal implication;
it does not infer universality from sampling feasible potentials.

For each of the nine integer window starts s, the certificate supplies six
wires such that, for all their fifteen pair events a, EVERY integer t in
[L(a),U(a)] satisfies `(t-s) mod 9 < 5`. Consequently all six wires' mutual
crossings lie in that five-phase window for EVERY feasible integer retiming.
Every window therefore has capacity at least six. Normalizing an integer
root time only rotates integer windows and loses no candidate.

The exact bounds have widths zero for 122 events, one for 14 events, two
for 16 events, and three for one event. Importantly, considering just the
122 rigid events would not establish all nine windows; the interval bounds
on the remaining events close the argument.

This excludes selecting a prior integer retiming of this fixed abstract
cyclic incident order as a repair. It does not exclude a theorem restricted
to realizable planar projection orders, changing the incident orders, a
different reduction, or the original cardinality bound (18 is below 20).

## A second failed strengthening

Adding one wire produces the retained nineteen-wire clock with capacities
`[7,6,6,6,6,7,6,6,6]`. The insertion DP returns zero extensions at all twenty
initial slots. This computational result, combined with the written DP
characterization in `SINGLE_WIRE_INSERTION_RESEARCH.md`, excludes the proposed
claim that every clock with all windows larger than five can be extended
while keeping old pair times fixed. It is not needed for the path-bound proof.

## Reproduction and research consequence

From the project directory, run:

    python -B scripts/check_five_window_obstruction.py

This standard-library checker imports no solver, search generator, or other
research script. It independently reconstructs swaps, checks all triangles
and movement signs, computes window capacities, derives the path bounds, and
checks every integer in each certified event interval. It rejects `python -O`.
The nineteen-wire clock is also checked, but its nonextendibility is separately
reported by the insertion DP, not by this independent checker.

The discovery used deletion of old wire 12 from the retained seventeen-wire
clock followed by two insertions; the interrupted 2026-11-10 search had found
the fixed-clock example. The all-retiming obstruction was established during
the 2026-11-28 resumption. The earlier empirical success of five-window
selection, including canonical retimings, must not be treated as a lemma.
The two-window bound and multiplicativity of permutation capacity remain
valid, but their proposed universal five-window input is unavailable.

Free-colour unit collapse survives these witnesses: the independent checker
verifies explicit colourings at phases 3,4,7,8 for both the eighteen- and
nineteen-wire clocks. Every monochromatic triple after contraction satisfies
the period-seven clock inequalities. These are positive certificates, not
a proof that arbitrary clocks admit such a phase. The bad-triple hypergraph
is smaller than the set of all triples in a five-window clique, explaining
why the stronger window assertion can fail while collapse still succeeds.

## Minimum-event and minimum-active selection also fail

`minimum-phase.json` supplies a different nine-wire period-nine clock.
Its event counts at phases 0,...,8 are `[6,6,1,5,2,3,7,4,2]`; its active-wire
counts are `[7,5,2,8,3,5,6,5,3]`. Phase 2 is the unique minimum for both
statistics. Nevertheless the collapse with this middle phase, deleting [1,3],
has a complete bad five-set on wires 0,1,2,3,4. Their ten pair times are
`[4,3,1,1,2,1,1,0,0,3]` in lexicographic pair order. After the quotient map
F(0)=0, F(1)=F(2)=F(3)=1, F(t)=t-2 for t>=3, every triple in the five-set
has its two outer event times less than two apart. Any two-colouring has a
monochromatic triple among five vertices, so this phase cannot work.

The independent checker verifies the complete parent clock, both unique
minimum counts, and all ten bad triples. Thus neither choosing a phase
with fewest events nor choosing one with fewest active wires is a general
phase-selection proof. Other phases do work. This is another exclusion
of a proposed shortcut, not a counterexample to existential collapse.
