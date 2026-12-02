# A binomial hole-profile route to general family B

Status: the general inequality below is a conjecture. It is not a new Lean
assumption and does not enter the verified original-problem chain. Independent
finite certificates support two small instances. The original first gap is
still N=161,...,168; the new Lean interval 169..256 is recorded separately.

## Exact proposed statement and why it would suffice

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
