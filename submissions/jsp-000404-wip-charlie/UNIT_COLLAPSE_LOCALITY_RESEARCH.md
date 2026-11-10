# Local structure of unit-interval collapse

2026-11-10. This note sharpens the unproved induction in
[UNIT_INTERVAL_RETIMING_RESEARCH.md](UNIT_INTERVAL_RETIMING_RESEARCH.md).
The locality statements below have elementary written proofs; they have not
been formalized in Lean. The finite obstruction has an independent exact
checker. Neither establishes or refutes the phase-existential induction.

## Conventions and quantified premises

Use doubled time. The period is an integer q >= 7 (the intended application
has odd q), and the movement-sign delay is two. The schedule has a coherent
adjacent-swap refinement of a reversal, with integer event times. At any cut,
for a triple i < j < k in that cut's order, write a=t(i,j), b=t(i,k), c=t(j,k)
in [0,q). Coherence gives b between a and c. The delay conditions are

    |a-c| >= 2,   |a-b| <= q-2,   |b-c| <= q-2.

A collapse at integer phase k deletes the circular interval [k,k+2].
Deleting all wires of one colour retains the original adjacent-swap order.
It is valid precisely when no monochromatic triple violates one of the
three displayed inequalities with the new period q-2. Call these triples bad.
The restriction to integer phases is sufficient for a proof of existence;
failure at these phases alone would not refute an all-real-phase assertion.

## One short circular gap per triple

Suppose a <= b <= c; interchange a,c for the decreasing case. The three
directed opposite-movement gaps have lengths

    d1=c-a,   d2=q-(b-a),   d3=q-(c-b).

They lie in [2,q] and sum to 2q. Collapsing an interval of length two replaces
each d by d-L, where L is the length of its intersection with that directed
gap, using the periodic lift. Thus the triple becomes bad exactly when
d-L < 2 for at least one gap. Since 0 <= L <= 2 and d is integral, only d=2
or d=3 can matter. There is at most one such gap: two gaps at most three,
together with the third at most q, would give 2q <= q+6, contrary to q>=7.

For the unique short gap starting at integer x, direct interval intersection
gives the complete forbidden phase sets, modulo q:

* d=2: k in {x-1,x,x+1}; positive overlap is necessary and sufficient.
* d=3: k in {x,x+1}; overlap strictly greater than one is necessary and sufficient.

Consequently each triple is bad at either zero, two, or three consecutive
integer phases. This fact alone does not prove the existence of a colourable
phase: arbitrary temporal hypergraphs can place disjoint uncolourable cores
at every phase. A useful argument must retain schedule coherence.

## An exact five-phase window

For the collapse at k, instead use the initial order just before phase k-1.
The removed interval now has coordinates [1,3]. On integer coordinates
0,...,q-1 its monotone quotient map is

    F(0)=0; F(1)=F(2)=F(3)=1; F(t)=t-2 for t>=3.

Every upper-gap inequality is automatically preserved. Indeed let x<=y and
y-x<=q-2. If y<=3, then F(y)-F(x)<=1<=q-4. If x>=1, the same difference
is at most (q-3)-1=q-4. The remaining case is x=0,y>=4, where y<=q-2 and
F(y)-F(0)=y-2<=q-4.

Only the outer gap remains. Put u=min(a,c), v=max(a,c), with v-u>=2.
If u>=3, then F(v)-F(u)=v-u>=2. If v>=5 and u<=2, then F(v)>=3 and
F(u)<=1, so the gap is again at least two. In the remaining finite range
0<=u<v<=4 with v-u>=2, the only non-bad pair is (0,4). Hence:

**Exact locality lemma.** A triple is bad at phase k if and only if, in the
cut order at k-1, all three crossing times are in {0,1,2,3,4} and the two
consecutive-pair crossing times a,c differ by two or three.

Betweenness places b in the same window. Equivalently, take the inversion
graph between the orders before phase k-1 and after phase k+3. The bad triples
are its triangles except those whose outer pair times are 0 and 4. This
description removes q-scale inequalities from the fixed-phase colouring problem.

There is a simple sufficient condition. Orient local inversion edges by the
initial order; coherence makes this relation transitive. Give each vertex
the length of a longest chain ending there. An edge strictly increases this
height. If all heights are at most four, colour heights 1,2 one colour and
heights 3,4 the other. A triangle has three distinct heights, so cannot be
monochromatic. This criterion does not always select a phase: the retained
exact clocks at indices 267 and 479 of the earlier retiming collection have
local clique size at least five at every integer phase, while admitting free
collapse colourings. This observation is exploratory and is not needed by
the exact countermodel below.

## Genuine fixed-phase obstructions

Weak coherence does not eliminate complete bad five-vertex cores. One exact
q=9 example, in initial order A,B,C,D,E, has pair times

    AB=4 AC=3 AD=1 AE=1 BC=2 BD=1 BE=1 CD=0 CE=0 DE=3.

The adjacent reversal is CD,CE at time 0; BD,BE,AD,AE at time 1; BC at time 2;
AC,DE at time 3; AB at time 4. All original triple gap conditions hold.
Collapse [1,3]. Every outer triple gap becomes less than two: the sole
time-four edge AB is disjoint from both time-zero edges CD,CE. All ten
triples are bad, so the pigeonhole principle excludes two colours. This is
a normalized subclock of earlier retiming record 233, not a new original
problem counterexample.

More substantially, the absence of such a complete bad five-set is **not**
sufficient for fixed-phase colourability. The new eight-wire q=9 witness in
[nonclique-witness.json](verification/collapse-locality-20261110/nonclique-witness.json)
has 24 bad triples at phase zero, no complete bad five-set among its 56
five-subsets, and no valid colouring among all 128 assignments modulo
complement. Its integer pair times satisfy every triple condition, and an
explicit adjacent-swap reversal and cyclic signed-gap check certify the
schedule premises. Other phases have successful colourings, so this rules
out only the proposed fixed-phase obstruction classification.

Reproduce with the standard library alone:

    python -B scripts/check_collapse_locality.py

The checker verifies all parent inequalities, constructs an adjacent
reversal, checks every consecutive signed delay including the reflected
seam, compares the direct collapse constraints with the local window
description at every integer phase, exhausts all colourings, and enumerates
all five-subsets. Its exact results are in
[exact-check.json](verification/collapse-locality-20261110/exact-check.json).
The discovery solver is not part of the checking trust base. These are
computational certificates and written arguments, not Lean theorems.

## Remaining research question

The required claim still quantifies existentially over both a phase and a
colouring. Local uncolourable cores, including nonclique cores, are real;
trying to prove property B separately at every phase is therefore excluded.
A phase-selection or dynamic recolouring proof must use the evolution of
the coherent cut order, the two/three-phase lifespan of each bad triple,
and the consistency of overlapping local inversion windows. Alternatively,
the schedule may be retimed before selecting the phase, which is a weaker
sufficient induction claim and has not been ruled out here.
