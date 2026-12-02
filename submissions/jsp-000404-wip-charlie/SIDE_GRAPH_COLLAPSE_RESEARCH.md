# Side-graph collapse and a two-SAT formulation

2026-12-02. A written reduction and exact finite experiments, not a Lean theorem
or an all-period selection proof. This replaces the disproved height-uniform
restriction as a candidate to investigate; it does not repair the full proof yet.

Fix a normalized integer clock of odd period q >= 7, satisfying the ordered
triangle inequalities. Collapse [k,k+2] by

    F(t) = floor((t-k)/q)*(q-2) + max(0,(t-k) mod q - 2).

Use the cut immediately before k-1. A bad triple has all its pair events in
the five local phases 0,...,4 and outer-event distance less than four. Its
outer-event distance before collapse is at least two. This is the existing
five-window locality characterization, not an additional assumption on the
clock. The implementation checks bad triples directly using F, without relying
on a precomputed list or locality table.

Active wires have an event at the middle local phase 2. Fix their colours by
their movement directions there. The remaining wires are idle. Define the left
idle graph by idle-idle crossings at local phases 0 or 1; define the right graph
using phases 3 or 4.

Each graph is bipartite. Along a wire, movements at two adjacent phases cannot
be opposite. Thus its movement in the relevant two-phase interval gives a
consistent colour, and the two endpoints of every crossing have opposite
colours. Components may be flipped independently. This independence is what
was lost by requiring all wires of the same poset height to have the same colour.

Every all-idle bad triple contains an edge of each side graph. None of its pair
events is at phase 2, while its outer events have distance at least two. Both
outer events therefore cannot lie in {0,1}, nor both in {3,4}; there is an event
on each side. Consequently a proper colouring of either side graph already
prevents all-idle monochromatic bad triples.

An all-active bad triple is bichromatic under the prescribed middle colours.
Some edge of a bad triple is at phase 1, 2, or 3: otherwise all events would be
at 0 or 4, contradicting the outer distance being at least two and less than
four. At the indicated crossing its endpoints move oppositely. Their movements
at phase 2 agree with those at the crossing, by the adjacent-phase rule, so their
fixed colours are opposite.

It remains to forbid monochromatic mixed triples. For each forbidden colour b,
a triple with an active vertex of colour 1-b imposes no condition. Otherwise its
one or two idle vertices yield the clause that at least one has colour 1-b.
These clauses are units or binary clauses. Add the two clauses encoding different
colours on every edge of the chosen side graph. Together with the fixed active
colours, this is exactly a two-SAT description of this restricted family of
collapse colourings. It is a sufficient condition for unrestricted collapse;
equivalence to unrestricted collapse is not claimed.

`scripts/side_graph_collapse.py` builds these clauses using integer arithmetic.
Every negative two-SAT result carries implication paths from a literal to its
negation and back. Every positive assignment is checked against all actual
contracted bad triples, all prescribed active colours, and all chosen graph
edges. An assertion also checks the all-idle edge-cover property for every
encountered bad triple. None of this finite computation proves existence of a
suitable phase for an arbitrary clock.

On the nineteen-wire height-uniform counterexample, right-side solutions exist
at cuts 3 and 7, and left-side solutions at cuts 4 and 8. These are precisely its
four successful cuts under arbitrary idle colouring with active colours fixed.
The program also passes all 91 odd-period samples in the retained cyclic
retiming audit, and the sharp eighty-wire period-thirteen example. The retained
retiming audit requires first reordering wires by its recorded cut order and
normalizing pair times to `(potential-1) mod q`; raw potentials are not clocks
in the range [0,q). The script deliberately rejects unnormalized inputs.

The separate 240-second directed exchange search considered 8,916 distinct
nineteen-wire period-nine clocks and found no all-phase, both-side obstruction.
Its best clock still had four successful phase/side choices. This is bounded
empirical evidence, not proof. No repeated unchanged search is justified by it.

The unresolved issue is global: must some phase and one of the two sides have
a satisfiable implication graph? A proof would need to relate contradictions
at different cuts, or use additional properties of realizable planar orders.
Neither implication has been established. In particular, the success of a
two-SAT algorithm at the tested phases cannot be substituted for this missing
quantifier.

One tempting simplification is already false: removing all unit clauses need
not make a fixed-phase side-graph formula satisfiable. The five-wire exact
clock in `verification/side-graph-collapse-20261202/binary-obstruction.json`
has period nine and pair times, in lexicographic order,

    [1,8,7,7,8,7,7,6,6,0].

At cut 8, wires 3 and 4 are active, with colours 1 and 0 respectively; wires
0,1,2 are idle. The left idle graph has edges 02 and 12, so its proper colouring
requires x0=x1. The two bad triples 013 and 014, with oppositely coloured
active vertices, require x0!=x1. All six clauses in this contradiction are
binary; no unit is needed. Equivalently they encode a triangle of XOR edges.
This is a five-wire subclock of normalized retained sample 3, and its original
triangle inequalities are checked directly by the script. Other cuts and the
right-side choice still work, so it does not refute global side selection.
It rules out reducing all side-graph failures to propagation of anchored units.

Further checks include the older nine-wire forced-interval obstruction and
the eight-wire nonclique collapse obstruction. Both admit side-graph choices;
the middle-phase prescription here is weaker than prescribing colours over
the entire two-phase collapsed interval. These distinct conditions must not
be conflated. Also, neither implication between a right-side solution at cut k
and a left-side solution at cut k+1 holds on the 91 retained samples (59 and
16 failed implications respectively). The paired successes of the nineteen-wire
witness therefore do not supply a general adjacent-cut transport rule.

A literature check of the primary paper [Representing Permutations with Few
Moves](https://arxiv.org/abs/1508.03674) found results counting straight moves
per wire, not a bound on our common periodic phase schedule with delay two.
Its abstract does not provide the required global selection theorem. The
connection with 321-avoiding two-phase permutations is only a possible change
of language at present, not a new bound or a source-based proof repair.

A subsequent adversarial SMT synthesis at N=13, q=11 checked four coherent
models and learned 75 clauses excluding their successful fixed colourings.
It returned UNKNOWN (`canceled`) after 50.234 seconds. The initially incorrect
negative-side contraction formula was corrected and exhaustively compared with
the exact integer contraction on every phase before this run. Neither an
obstruction nor an UNSAT proof was obtained. See local
`artifacts/side-graph-cegis-13-11-20261202.json`; do not count this timeout as
evidence of universal selection.

An exact component-quotient audit subsequently checked 94 retained clocks
(91 normalized original samples, the nineteen-wire height obstruction, the
39-wire unique-core clock, and the sharp eighty-wire clock). Contracting each
bipartite side component to one flip variable preserves the formula exactly;
each idle vertex is its component variable XOR its fixed bipartition parity.
Across 2,344 phase/side choices, 314 formulas are unsatisfiable. Of these, 261
already have opposite unit requirements on one component, but 53 require
cross-component constraints. In three cases, even the quotient's binary-only
subformula is unsatisfiable. Thus component contraction does not reduce all
failures to single-component conflicts or anchored unit propagation.

This is an exploratory integer audit, not a universal structural theorem or
a new independently preserved countercertificate. The script and full retained
examples are `artifacts/audit_side_components_20261202.py` and
`artifacts/side-components-audit-20261202.json`. The quotient's satisfiability
was compared with the original formula on every choice. This calculation
does not decide global phase selection.
