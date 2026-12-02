# Middle movements and four idle levels

2026-12-02 update: **the all-phase six-rule selection conjecture is false.**
The exact nineteen-wire, period-nine witness and independent checker are in
`verification/idle-height-obstruction-20261202/`. All 54 phase/rule combinations
fail. Arbitrary idle-vertex colourings with the middle active colours fixed
still succeed at phases 3, 4, 7, and 8. The four-level reduction below remains
a correct description of a restricted family, but no longer a viable universal
selection theorem. Earlier successful finite samples did not justify it.
The independent checker subsequently tested all sixteen assignments to the
four heights, including unbalanced ones: all 144 phase/assignment choices
fail. Thus this witness excludes every height-uniform rule with the prescribed
active colours, not just the original six balanced choices.
The subsequent 240-second directed exchange search tested 8,993 distinct
nineteen-wire clocks for arbitrary idle colours with middle movements fixed;
it found no all-phase obstruction (best retained clock had four successful
phases). This is bounded empirical evidence only. The smaller uniform-height
counterexample already invalidates the earlier universal six-rule route.

2026-11-28. Written reduction; selection remains unproved. No new Lean theorem.

Fix a collapse at k and view the five-phase window in the order before k-1.
Call wires active when they have an event at the middle phase k+1 (local time2).
Fix each active wire's colour by its movement direction in that phase.
Call all other wires idle. On the idle wires form the inversion poset over
this five-phase window, oriented by the initial cut order.

The idle poset has height at most4: its middle phase does nothing, while
each of its two remaining two-phase pieces has reversal capacity at most2.
Multiplicativity therefore bounds capacity by4. Give each idle wire its
longest-chain-ending height h in {1,2,3,4}. Poset edges strictly increase h.

Any bad triple consisting only of idle wires has three different heights.
Assigning any two height values to colour1 and the other two to colour0
therefore prevents all such monochromatic bad triples. There are six choices.

A bad triple consisting only of active wires also cannot be monochromatic.
The local bad-triple formula ensures an edge at time1,2 or3. Its endpoints
have opposite movements at that event. Both are active at time2, and the
delay2 rule makes their time2 movements equal to their respective movements
at the nearby event. Thus their fixed colours are opposite.

Only mixed triples remain. Two active vertices of the same colour b and
one idle height h impose x_h=1-b. One active colour b and two idle heights
h,j impose (x_h!=b OR x_j!=b). Oppositely coloured active vertices impose
nothing. Hence the six candidate colourings can be checked using clauses
on only FOUR height-colour variables, with exactly two true. This is an
exact characterization of this restricted family of colourings, not of
all possible collapse colourings.

The new sufficient selection conjecture asks for some phase where one of
these six assignments works. It passed93 retained clocks (91 previous plus
the new18/19-wire clocks),1617 distinct19-wire extensions in the deletion/
two-insertion neighbourhood of the18-wire clock, and30 distinct retimings
of the sharp10/20/40-wire constructions. These finite checks are not proof.
The simpler monotone idle order-ideal colouring fails both new witnesses;
allowing nonmonotone pairings of the four levels is essential even here.

Exploratory scripts remain in the local ignored artifacts directory, outside
the verified Lean chain. Scripts: idle_height_colouring_20261128.py, idle_height_neighbourhood_20261128.py,
refute_idle_height_20261128.py, under artifacts/. The last is a bounded
adversarial SMT search. Its first assembly had a self-pair indexing bug at
the reflected seam, corrected before any successful solver query.


Further checks: 277 distinct retimings of sources23,267,479 and the18-wire
counterexample also pass. However, among1139 individual phases of91 clocks,
12 phases admit free colourings but none of the six height rules. Thus the
restricted family is strictly stronger than unrestricted fixed-phase
colourability; no fixed-phase equivalence is claimed.

The minimum-event/minimum-active phase shortcuts have both been refuted by
a nine-wire clock with a unique common minimum at phase2 and a badK5 under
collapse[1,3]. This counterexample and independent checks are now recorded
in FIVE_WINDOW_OBSTRUCTION.md. Sampling alone had misleadingly supported
both shortcuts on all93 retained clocks.

All-phase six-rule SMT/BV searches at(9,9)40seconds and(8,9)30seconds time
out; these are not mathematical evidence for the conjecture. A finite-domain
backend returnedUNKNOWN without a useful answer and is not an UNSAT result.
No new all-period selection theorem or formalized lemma has been obtained.
