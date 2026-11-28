# Exact insertion of one wire

2026-11-10. This note gives an elementary characterization and a polynomial
dynamic program for extending a fixed coherent integer clock by one wire.
All old pair times remain fixed; the order of old simultaneous swaps may
be refined differently. The argument is written, not yet Lean formalized.

The independent standard-library implementation is
`scripts/check_single_wire_extension.py`. It agrees with the separate
triangle-CSP enumeration on the retained seventeen-wire clock and with
exhaustive small-clock enumeration.

## Data and states

Let there be N old wires, numbered in initial order 0,...,N-1, with integer
half-period q>=3. Every pair crosses exactly once at a phase in 0,...,q-1;
the final order is reversed. Opposite movements on a wire are separated
by at least two, including the seam where movement signs are reflected.

Let P_t be the old order before phase t, so P_q is the reverse of P_0.
Fix the initial insertion slot r0, between zero and N. Write

    L0 = {0,...,r0-1},   R0 = {r0,...,N-1}.

A state at a phase boundary records the slot r of the new wire, the
movement symbol in the preceding phase, and the movement symbol in phase
zero. Symbols are -1 for left, 0 for idle, and +1 for right. The latter
symbol is retained only to check the reflected seam at the end.

For a slot transition r -> s during phase t, put

    X = prefix(P_t,r),   Y = prefix(P_(t+1),s).

Here prefixes are sets of old wires, not numerical intervals in the
initial order.

## Complete transition criterion

The transition is allowed exactly under the following conditions.

1. X and Y are nested. If X=Y the movement is idle. If X is properly
   contained in Y, movement is right and the new crossings are C=Y\X.
   If Y is properly contained in X, movement is left and C=X\Y.

2. For a right move, C is contained in R0; for a left move, C is contained
   in L0. This excludes second crossings without storing a crossed subset.

3. Every old v in C permits its new movement at phase t. If the new wire
   moves with sign d, v moves with sign -d. Inspect every old event of v
   at lifted phases t-1,t,t+1. Every nonempty old movement there must have
   sign -d. When a phase crosses the seam, negate its old sign. Events at
   all other integer phases are already at distance at least two.

4. If both the preceding phase and the current phase are nonidle for the
   new wire, their movement symbols must agree.

At the end require slot N-r0. Also, if the new wire is active in both
phases q-1 and zero, their symbols must be opposite: after reflection the
first symbol is negated, and the two consecutive lifted movements must
agree. An idle boundary phase imposes no additional seam restriction.

Additional requirements that particular new pair crossings lie in a
prescribed set of phases are local filters on C, so do not change the DP.

## Necessity

Within one integer phase a wire cannot move in both directions: that
would be an opposite movement pair at distance zero. An old swap not
involving the new wire does not change the set of old wires to its left.
Each rightward new crossing adds precisely one old wire to that set; each
leftward new crossing removes one. Thus X,Y must be nested and C and d
are exactly as stated.

A wire initially to the right of the new wire can only be crossed by a
rightward move, and a wire initially to the left only by a leftward move,
because their relative order changes exactly once. This gives condition 2.
Conditions 3,4 and the final seam check are the old/new signed-delay
conditions at distances zero or one. The terminal slot follows from full
reversal.

## Sufficiency, including simultaneous swaps

This is the point at which merely checking nested prefixes could otherwise
hide an order-realizability assumption. Insert the new wire in slot r of
P_t and slot s of P_(t+1), obtaining two augmented endpoint permutations.
For two old wires, their relative order changes exactly when it changes
in the original phase, so the old inversion pairs are unchanged. For a
pair consisting of the new wire and old v, its relative order changes
exactly when v lies in X symmetric-difference Y, namely C. Thus the full
inversion set consists of the old phase pairs and precisely the prescribed
new pairs.

Any two finite permutations admit an adjacent-swap sorting sequence that
swaps each inversion pair exactly once and swaps no other pair: repeatedly
swap an adjacent inversion with respect to the target order. Each step
reduces the inversion count by one until the target order is reached.
Apply this elementary procedure to the two augmented endpoint orders.
The new wire moves in only the direction d because X,Y are nested. An old
wire's original phase movements already had one sign; if it receives a
new crossing, condition 3 at phase t ensures that this new movement has
the same sign. Therefore the constructed sequence is a valid simultaneous
phase refinement. It realizes all old pair times, even if it reorders
commuting old simultaneous events.

The old wires' original delay conditions remain valid. The only newly
introduced comparisons at distance less than two are with a new crossing
at a neighboring or equal phase, which condition 3 checks explicitly.
Two copies of the same new pair event are q>=3 apart. For the new wire,
one-direction movement in each phase and condition 4 check all distances
zero or one away from the seam; the final sign test checks the seam.

It remains to verify exactly-once crossing. A wire in R0 starts outside
the prefix and ends inside it, since the terminal prefix of length N-r0
in the reversed old order is R0. It can only be added, never removed,
by condition 2. Thus it is added exactly once. A wire in L0 starts inside
and ends outside and can only be removed, so is removed exactly once.
The terminal augmented order is the reverse of the initial augmented
order. Hence every accepted DP path is a genuine extended coherent clock.

The converse and construction prove exact equivalence, without any
Euclidean realization assumption.

## Complexity and counting

The set of already crossed old wires at a phase boundary is determined by
the current prefix and the initial prefix; it is their symmetric difference.
There is no exponential crossed-set state. For fixed r0 there are at most
9(N+1) states per phase. Each state considers N+1 destination slots. Using
prefix bitsets and precomputed old-wire eligibility gives O(q N^2) bitset
transitions per initial slot, or O(q N^3) for all slots. Counting paths uses
integers of at most O(N log q) bits because there are at most q^N distinct
crossing-time vectors for a fixed slot.

Every phase-boundary slot path determines its crossing-time vector, and
every valid vector determines that path. Thus ordinary path counts count
distinct extended clocks, not different simultaneous-swap refinements.

For a fixed source slot and chosen movement direction, admissible
destination slots form an interval, possibly empty. For example, on a
right move the target prefix must contain X and may add only eligible
old wires in R0. As its length increases, containing X becomes true once,
while avoiding an ineligible newly added wire remains true only up to its
first occurrence. This interval property is local to a transition; no
claim that all reachable slots form one interval is made.

## Independent finite verification

Run from the project directory:

    python -B scripts/check_single_wire_extension.py

For the retained seventeen-wire q=9 clock, the DP finds exactly three
unrestricted insertion types, all at initial slot 1. Their vectors differ
only at old wire 4, whose new crossing phase is 0,1,or2. These agree with
the separate arc-consistency/backtracking computation. The unique good
five-phase window starts at 1. There are exactly nine old five-wire
cliques in phases 1,...,5; forcing the new wire to cross all vertices of
any one clique within those phases fails at each of the eighteen slots.
All 162 constraints are therefore infeasible with old times fixed.

As a separate check of both necessity and sufficiency, the script exhausts
all 40 coherent three-wire clocks at q=5, all four insertion slots, and all
125 candidate new crossing vectors per case. DP counts agree exactly
with the direct four-wire triangle conditions in all 160 cases.

The committed result is
`verification/single-wire-extension-20261110/exact-check.json`. It records
the source hash, all three positive vectors, reachable-layer cardinalities
for every negative instance, and the exhaustive regression scope. These
are exact computational checks, not Lean kernel certificates.

## Maximality route proposed on 2026-11-10, refuted on 2026-11-28

The sufficient theorem below is now excluded by the nineteen-wire clock in
`FIVE_WINDOW_OBSTRUCTION.md`: all its windows have capacity at least six,
but the DP finds no extension in any of its twenty initial slots. The
following paragraphs retain the historical proposal, not a current conjecture.

A potentially useful sufficient theorem is:

    If every cyclic five-phase window has LDS at least six, then the clock
    admits one more wire with the same q and all old pair times fixed.

If true, repeated insertion would preserve all old six-wire window
witnesses and hence preserve the premise. It would produce arbitrarily
large clocks, contradicting any established finite capacity bound at q.
Thus this extension theorem would imply the desired good-window selection.
Equivalently, it suffices to show that every inclusion-maximal clock has
a five-phase window of capacity at most five.

The DP now makes nonextendibility an explicit finite reachability barrier,
but no argument currently converts that barrier into a good window. Neither
the three-extension enumeration nor maximality of a particular resulting
clock proves the general theorem. Reachability may depend on many phases;
an unjustified localization of the barrier to five phases would reintroduce
the central missing step.
