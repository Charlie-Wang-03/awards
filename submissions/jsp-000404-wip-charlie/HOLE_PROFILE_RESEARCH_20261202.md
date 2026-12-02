# A binomial hole-profile route to general family B

Status: the general inequality below is a conjecture. It is not a new Lean
assumption and does not enter the verified original-problem chain. Independent
finite certificates support two small instances. The original first gap is
still N=161,...,168; the new Lean interval 169..256 is recorded separately.

## Exact proposed statement and why it would suffice

Update: the C15,h=3 instance now has an independently verified complete finite
certificate for f_3<=85, using conditional integer duals followed by RUP.
See `verification/fifteen-three-hole-20261202/`. Its complete Lean interpretation
is pending. This does not settle C15,h=5 or the general proposed inequality.

Let q=2n+1 with n>=2. Consider a finite family of maximal proper partial
two-colour rows on Cq. Require a single shared phase for every pair of rows,
opposite occupied bits at that phase, and triangle coherence: the movement
directions obtained by untwisting phase parity orient each triangle as a
linear order, and the outer-pair phase lies between the other two phases.
This is the shared-phase coherence used in the C13 certificates, not merely
the weaker assertion that each triangle has some independent phase choices.

Let f_h count rows with h empty coordinates. Local maximality forces holes
to be independent and the occupied bits to alternate after holes are removed.
Consequently h is odd and 1<=h<=n. The proposed inequality is

    f_h <= R(n,h) := 2*choose(n,h) + choose(n-1,h-1).

It is a componentwise strengthening of the desired total capacity and might
be false even if the original problem is true. It must be tested on arbitrary
maximal extensions, not only on a convenient extension of each original row.
If it holds, summing over odd h gives, for n>=2,

    sum_h R(n,h) = 2*2^(n-1) + 2^(n-2) = 5*2^(n-2).

The existing projection/winding/half-grid chain would then provide the full
family-B lower bounds. Completing every local row preserves all original
shared events and their coherence. A parameterized Lean bridge and a proof
of the proposed inequality are both required; neither is supplied by fitting
the observed sequence or by checking finitely many periods.

## Why the known sharp construction gives exactly this profile

This is an analysis of the existing attributed three-root binary construction,
not a claim of a new sharpness construction. Take root groups A,B,C of sizes
2^(n-1), 2^(n-1), 2^(n-2). The doubled root-crossing phases are AB=0, AC=1,
BC=2n. Internal first-differing-bit phases are respectively

    A: 3,5,...,2n-1; B: 2,4,...,2n-2; C: 3,5,...,2n-3.

For A, the occupied bits along the odd internal phases are the binary digits.
The bounding occupied bits are 0 and 1. Every intervening free coordinate is
forced occupied when its two occupied neighbours agree and forced empty when
they differ. Thus the hole count is the number of transitions in
(0,x_1,...,x_(n-1),1). Choosing its h transition positions gives choose(n,h)
rows. For B the internal digits are complemented, with the same two different
boundary bits, and gives the same count.

For C, phase zero is always a hole between the two opposite root bits. Along
the internal odd phases the boundary bits are both 1. The final gap has two
free coordinates before the fixed root bit 0. A last internal bit 1 allows
both coordinates to be filled; a last internal bit 0 forces one hole, with
two possible positions. Its effective final boundary bit is therefore 1.
Every maximal extension has the same hole count. It is one plus the number
of transitions in (1,x_1,...,x_(n-2),1), hence choose(n-1,h-1) possibilities.
The boundary case n=2 has no internal C digits and one hole.

This proves the displayed histogram for these weak clocks by elementary
binary-word counting. Its row interpretation and histogram have not yet
been formalized in Lean. The existing construction's original epsilon
sharpness theorem was already formalized independently of this refinement.

Computed cross-checks for q=5,7,...,19 agree. In particular q=15 gives
h=1,3,5,7 counts 15,85,57,3. The two middle universal bounds remain open.

## Falsification and finite certificates

`artifacts/audit_hole_profile_bounds_20261202.py` checked 94 retained exact
clocks, including the earlier obstruction examples. For each nontrivial group
(whose proposed bound is below the number of wires), it counted all wires
that admit any maximal extension with that hole count. Bounds at least the
number of wires hold trivially and were not exhaustively enumerated. No
violation was found. This remains finite evidence only.

`verification/hole-profile-20261202/` now preserves independently checked
finite refutations of 12 three-hole rows at q=9 and 27 three-hole rows at q=11.
The checker independently verifies the full catalog, every geometric clause,
the exact rational support weights, the counter semantics' clause template,
and every RUP hint. These finite refinements are not yet Lean theorems.
The corresponding bounds 11 and 26 agree with R(4,3) and R(5,3).

At q=15, all three-row conflicts were enumerated for the occupied-length-10
and occupied-length-12 groups, yielding 58,920 and 1,470 clauses. Each clause
was separately rechecked by triangle-domain propagation before solver use.
The length-10 target 58 has accumulated 60,420 clauses of geometric conflict;
the length-12 target 86 has 1,690. Both latest 180-second CNF runs timed out.
Neither result establishes the desired bounds 57 or 85.

The later pair-phase-witness encoding also timed out at both targets after
120 seconds. Its auxiliary variable for a row pair and phase is forbidden
when any selected third row excludes that phase; a selected pair must retain
at least one such witness. This is stronger propagation than learning one
projected core at a time, but did not produce a finite bound. These exploratory
auxiliary clauses have not entered the independent certificate checker or Lean.

## Row-constrained insertion and a relaxation diagnostic

`verification/hole-profile-insertion-20261202/` preserves a different test:
remove one to three wires from a sharp homogeneous subgroup and rebuild it
using exact one-wire insertion, carrying all permitted new maximal-row codes
as bitsets through the state graph. Its README gives the layer induction and
the limits of the result. The standard-library implementation matches direct
exhaustive enumeration in 120 small cases. A separate replay checks the saved
final clocks, their full event/triangle conditions, and the initial fixed-row
nonextendibility in every insertion slot.

The finite searches reported 576 distinct clocks at q=13,h=3, 86 at q=15,h=3,
and 413 at q=15,h=5. No clock exceeded the conjectured component bound. The
random paths are not uniform, and the full search histories are not replayed
by the retained verifier. No general inequality follows. These searches differ
from the earlier unrestricted sparse-core exchanges: row membership in the
prescribed hole group is maintained during insertion.

A floating conditional-LP diagnostic added all currently learned geometric
conflicts and fixed one selected row, checking every symmetry-orbit
representative. For q=15,h=3 the reported relaxation optima remain between
87.17 and 87.5; for h=5 between 62.02 and 63. These are not exact certificates,
but show that this particular single-anchor LP computation did not establish
the desired integer bounds 85 and 57. Merely rerunning that relaxation is not
a next proof step. Direct capped-totalizer cardinality encodings also timed
out at both targets after 120 seconds, without producing a first model or
refutation. Their small wrong-output regression passed 640 cases; that does
not certify these large instances. Neither encoding improvement currently
closes a mathematical gap.

A subsequent degree-two relaxation enforces shared orbit moments x_i,y_ij,
all packing/core inequalities conditioned on selection and nonselection of
each row, and the exact-cardinality identities. At q=15,h=3,N=86 it has an
**exact feasible solution with denominator ten**. The independent checker
`scripts/check_pair_moment_obstruction.py` verifies the entire explicit model
in `verification/pair-moment-obstruction-20261202/`, including symmetry closure.
This rules out proving 85 from that particular finite linear relaxation alone.
The solution is not an actual row family: an explicitly checked integer square
has purported expectation -4776340/10. Nonnegativity of all squares is therefore
a genuinely additional necessary condition. Exploratory square-cut iterations
are not yet an exact capacity certificate and have not entered Lean.

The subsequent Fourier-block search produced a different point that also
satisfies positive semidefiniteness. It was converted to a rational point and
an integer-checkable Gram plus diagonally dominant residual certificate.
`python -B scripts/check_pair_moment_obstruction.py --psd` passes. Consequently
the specified finite degree-two semidefinite relaxation cannot prove the
three-hole bound 85. This is not a coherent row family or an original
counterexample. See `MOMENT_CAPACITY_RESEARCH_20261202.md` and
`verification/psd-moment-obstruction-20261202/`. Do not continue the unchanged
square-cut loop; additional shared-phase information or a different structure
is necessary for that route.

## Elementary boundary groups: a written general proof

The following two group bounds need only pair separation. They do not require
triangle coherence. They are written arguments, not new Lean dependencies.

For any q=2n+1, a maximal proper row with one hole has alternating occupied
bits on the path obtained by deleting that hole. Each of its two full binary
extensions has exactly one equal-neighbour edge. Conversely there are exactly
2q such full words: choose that edge and its common bit, then alternation fixes
every other bit consistently because q is odd. Thus each row covers two of
2q words. Separated rows have disjoint extension sets, giving f_1<=q=R(n,1).

Now let n be odd, so q=2n+1 is 3 modulo 4, and consider n-hole rows. There are
n+1 occupied sites. Independence of the holes implies that, among consecutive
occupied sites, exactly one gap has length one and all n other gaps have length
two: their lengths sum to 2n+1. The position of the adjacent occupied pair and
its first bit determine the row, so there are 2q rows, transitively permuted
by rotations and bit complementation.

Let W be the 2q full binary words whose cyclic runs have lengths one, two,
two,...,two: exactly one run of length one and n runs of length two. There are
n+1 runs, an even number, so these cyclic words exist. The singleton position
and its bit determine a word uniquely. Each word has n+1 unequal-neighbour
edges. For each such edge e -> e+1 there is exactly one compatible n-hole row
whose adjacent occupied pair is that edge: occupy e and e+1,e+3,...,e+2n-1,
and use the word's bits. To check alternation, rotate the singleton to zero.
Then the unequal edges have even initial indices, and the only failure of
w(t+2) != w(t) is t=q-1. The displayed occupied chain contains zero and never
uses q-1 as the beginning of a length-two step (if e=q-1, its first step has
length one instead). Hence all its length-two steps alternate, as does its
initial unequal edge. Conversely a compatible row's adjacent occupied edge
must be an unequal edge of the word. This proves that each word covers exactly
n+1 rows.

Rotation and complementation preserve compatibility and act transitively on
the 2q rows. Double-counting incidences with the 2q words therefore shows that
each row has exactly n+1 extensions in W. For a separated family of size f_n,
disjointness gives (n+1)*f_n <= 2q = 4n+2 < 4(n+1), hence f_n<=3=R(n,n).
The bounds coincide at n=1. For the intended n>=2 range, the second argument
applies to odd n>=3. These endpoint counts leave all middle hole groups open.

## One literature comparison already ruled out

The fixed-cardinality weak-separation theorem of Oh, Postnikov and Speyer
bounds a maximal weakly separated family of k-subsets of an m-cycle by
k(m-k)+1. Its separation condition forbids alternating elements of the two
set differences. See their [primary paper, definition 3.1 and theorem 3.3](https://arxiv.org/pdf/1109.4434).
There is no direct identification with the hole sets here: the sharp q=15
clock has 85 distinct three-hole sets, exceeding that theorem's bound 37.
For example catalog rows 1312 and 847 have holes {10,12,14} and {1,11,13},
whose differences alternate six times. Thus a naive application of weak
separation to the existing hole coordinates is invalid. A different proved
representation would be necessary; none is asserted.

An attempted even-period analogue also needs a different model: untwisting
the movement signs at even period gives a twisted seam, rather than the
proper two-colouring condition on the ordinary coordinate cycle. Do not
extend the odd-period statement by changing only the parity of h.
