# Sparse phase colouring and the remaining family-B bound

2026-12-02. Written reduction and exact finite experiments, outside the Lean
proof chain. No universal core-selection theorem has been proved. The verified
original coverage remains all family A and every 3<=N<=160; B(n>=7) is open.

## A weaker target than sign-preserving MIS representation

Let q>=5 be odd, and let a normalized coherent ordered clock assign a phase
t(i,j) in {0,...,q-1} to each pair of distinct wires. Use the established signed
rows (P_v,N_v), obtained by reversing the original movement sign at odd phases.
Both supports are independent sets of Cq, they are disjoint, and at their pair
phase two different wires have opposite signs.

Choose five cyclic coordinates C with all five cyclic gaps odd. The complement
can be partitioned into (q-5)/2 pairs of adjacent original coordinates: in each
gap, pair its interior coordinates consecutively. Let G_C have the wires as
vertices and an edge ij precisely when t(i,j) belongs to C.

**Conditional capacity statement.** If G_C has a proper five-colouring, then

    number of wires <= 5 * 2^((q-5)/2).

Here is a complete written proof of the implication. On each complementary
adjacent pair {a,b}, choose one endpoint for each row, including every positive
coordinate in the pair and excluding every negative one. Such a choice exists:
the pair contains at most one positive and at most one negative, and they are
disjoint. Encode a wire by its graph colour and these binary endpoint choices.
For any two wires, if their crossing phase lies in C, their graph colours differ.
Otherwise it lies in a complementary pair. One wire is positive there and must
choose that endpoint, whereas the other is negative there and must choose the
other endpoint. Their binary words therefore differ. The combined encoding is
injective, and the displayed capacity follows by counting its codomain.

This implication does not require that the five colours themselves be maximal
independent sets of C5. An MIS encoding supplies a proper colouring of G_C by its
five core codes, so the new condition is weaker. It also does not require five
consecutive phases. The existing all-retimings five-window counterexample thus
does not settle this formulation.

The missing quantifier is still substantial: select such a core for every
coherent clock, or first select an appropriate retiming and then a core. The
fixed-clock assertion is stronger than the retiming assertion. Neither is used
as a theorem in Lean. The core graph can be nonperfect: on the eighteen-wire
five-window witness, core `(0,1,2,5,6)` induces the five-cycle
`1--12--8--14--16--1` on those five wires, with no other edges among them.
Consequently a clique bound cannot be substituted for a colouring argument
by assuming perfection, as one can for consecutive-window permutation graphs.

## Exact finite checks

`scripts/sparse_phase_colouring.py` checks the original ordered-triangle
conditions, constructs every odd-gap five-core, and uses bounded DSATUR to find
five-colourings. Each positive result checks every graph edge, constructs the
complementary binary coordinates, and checks injectivity of the combined codes.
Search exhaustion and node limits are distinguished; a limit is UNKNOWN.

Three existing independently preserved clocks give positive examples:

* The nine-wire q=7 counterexample to **every** triangle-free MIS encoding at
  its fixed schedule has six successful sparse cores, without retiming. Thus
  this colouring criterion avoids a known obstruction to the stronger coding
  proposal, even with arbitrary coordinate polarities allowed there.
* The eighteen-wire q=9 counterexample to consecutive five-window selection
  has five successful sparse cores at its original schedule.
* The nineteen-wire q=9 obstruction to all uniform idle-height colourings has
  two successful sparse cores at its original schedule.

These three audits finish without unknown cases. Positive certificates are
preserved in `verification/sparse-phase-colouring-20261202/positive-witnesses.json`.
`python -B scripts/check_sparse_phase_colouring.py` independently replays their
triangle conditions, core colouring, binary coordinates, and injectivity without
running or importing the search. The inputs are respectively
`verification/independent-encoding-obstruction-20261105/counterexample.json`,
`verification/five-window-obstruction-20261128/witness.json`, and
`verification/idle-height-obstruction-20261202/witness.json`. Reproduce with:

```powershell
python -B scripts/sparse_phase_colouring.py INPUT --all-cores --output OUTPUT
```

Local outputs are `artifacts/sparse-colour-{fixed-mis-obstruction,
five-window-obstruction,height-obstruction}-20261202.json`. They are finite
research evidence, not a proof of selection or of any new original cardinality.

The 91 normalized retained odd-period clocks also pass, with no UNKNOWN result.
The sharp eighty-wire q=13 clock has a five-colourable core `(0,1,2,11,12)`.
Restricting that clock to its forty even-indexed wires and taking its optimal
critical-root retiming gives q=11. All 77 sparse cores of this new forty-wire
clock were checked: four admit five colours, and every other core has an
explicit six-clique among wires sharing one complementary binary word. These
larger exploratory clocks and outputs are retained locally under `artifacts/`.

A 240-second directed exchange search tested 8,980 distinct nineteen-wire q=9
clocks (736 exchange steps), finding no failure of all sparse cores. Its best
clock retained two successful cores. This is bounded evidence only. The local
script is `artifacts/search_sparse_colour_exchange_20261202.py`; an unchanged
repeat is not justified. The subsequent q=11 search uses the exact insertion DP
instead of the earlier constraint-enumeration insertion routine.

That q=11 search checked 5,697 distinct thirty-nine-wire clocks over 448 exchange
steps in 240 seconds. Its best clock has **exactly one** good core, `(1,2,3,4,5)`.
This uniqueness no longer relies on negative outputs from the colouring search:
`verification/sparse-phase-colouring-20261202/unique-core-39.json` gives a
six-clique for each of the other 76 odd-gap cores, as well as a proper
five-colouring and injective combined code for the surviving core. The independent
checker enumerates all 77 cores and verifies every certificate directly.
Thus a universal assertion promising at least two distinct good cores is false.
This is an abstract coherent clock; Euclidean realizability has not been proved.

The same cyclic wire order has optimal doubled period eleven. Its critical-root
retiming admits six core/polarity MIS encodings, so this example does not refute
the critical-clock MIS proposal either. The exact local audit is
`artifacts/sparse-colour-39-critical-audit-20261202.json`. Do not treat changing
the clock as a symmetry of the fixed-clock uniqueness assertion.

The exact single-wire insertion DP enumerates 92 extensions of this particular
clock to forty wires: 8, 28, and 56 at initial slots 0, 1, and 2, and zero at
the other slots. All 92 were explicitly generated and passed the original
triangle conditions and sparse-core colouring check. Thus a single insertion
into this clock does not destroy its last core. The local record is
`artifacts/unique-core-39-extension-audit-20261202.json`. This finite extension
statement is not a universal insertion or core-preservation lemma.

The subsequent one-delete/one-insert audit exhausted all 39 deleted wires and
all 39 reinsertion slots. It generated all DP vectors in every case, yielding
7,664 distinct clocks including the original. Every one preserves the old core
`(1,2,3,4,5)`; no colouring node limit or incomplete enumeration occurred. The
run took 111.468 seconds. Its local script and record are
`artifacts/exhaust_unique_core_neighbours_20261202.py` and
`artifacts/unique-core-neighbour-audit-20261202.json`. This excludes a single
exchange as a way to destroy this particular core, not multiple exchanges or
the global selection statement.

A different 240-second search deleted two to five wires and regrew them by
sampling exact insertion-DP paths. It tested 2,517 distinct thirty-nine-wire
clocks in 2,620 rounds, with 100 partial regrowths unable to finish. None
destroyed the old core. Path sampling was checked against the separate DP
counts; the run is retained in
`artifacts/sparse-core-multiwire-39-11-20261202.json`. This is another bounded
negative search result, not a connectivity or core-preservation theorem.

## A still weaker capacity allocation target

The core graph need not be coloured at all to obtain the cardinality bound.
For each wire, retain **every** compatible binary endpoint word on the
complementary adjacent pairs. These words form a nonempty subcube. If each
wire can be assigned one allowed word with at most five wires per word, then
counting immediately gives the same bound `5 * 2^((q-5)/2)`. The colour within
each bucket is just a distinct local index, with no requirement of consistency
between different buckets. Thus a proper colouring of G_C implies such an
allocation, but the allocation can exist when G_C contains a six-clique.

For a fixed core, ordinary capacity-five bipartite matching decides allocation.
A failed augmenting path gives a directly checkable Hall obstruction: a set S
of wires whose union U of allowed words satisfies `|S| > 5*|U|`. Successful
assignments and unsuccessful Hall witnesses were checked in an exploratory
standard-library implementation:
`artifacts/audit_core_capacity_matching_20261202.py`, with results in
`artifacts/core-capacity-matching-20261202.json`.

The numbers of feasible cores are respectively 6/7 on the fixed-MIS nine-wire
witness, 11/27 on the eighteen-wire five-window witness, 4/27 on the nineteen-wire
height witness, **10/77** on the thirty-nine-wire unique-colouring-core witness,
4/77 on the sharp forty-wire clock, and 15/182 on the sharp eighty-wire clock.
This is a genuine weakening of global core-graph colouring. The assertion that
**every** core permits allocation is already false on the nine-wire witness:
core `(0,3,4,5,6)` forces wires 0 through 5 to the same sole allowed word.
No universal existence result follows from these finite tests. General B is
unchanged, and no allocation-selection assumption has entered Lean.

The proposed simplification to Hall checks on **cube faces alone is false**.
An exact eighteen-wire q=9 example at core `(1,2,3,6,7)` has sixteen wires
confined to the three words `{1,2,3}`, violating capacity fifteen, while all
nine cube-face inequalities hold. The singleton loads are `(2,5,5,4)` and the
four edge loads are `(7,7,10,10)`; the full cube load is eighteen. Thus even
absence of every overloaded face does not imply a matching. The discovery
search found it after 1,895 distinct clocks; it still has seventeen feasible
cores and does not refute existential selection. The independent checker
`scripts/check_sparse_capacity_allocation.py` verifies this Hall obstruction,
every face inequality, and a positive assignment on the thirty-nine-wire
clock whose chosen core nevertheless has a six-clique. Certificates and
precise scope are in `verification/sparse-capacity-allocation-20261202/`.

## A possible maximality formulation, still unproved

A subsequent exact-DP exchange search at N=40, q=11 used the number of feasible
capacity cores, rather than graph colourability, as its objective. It tested
1,713 distinct clocks in 1,914 steps over 180 seconds and retained at least
four feasible cores. The seed was 20261208 and the output is
`artifacts/capacity-core-exchange-20261202.json`. This is bounded evidence only;
it does not prove a minimum of four or universal existence.

The earlier maximality route for **consecutive** windows is refuted in
`SINGLE_WIRE_INSERTION_RESEARCH.md`. The sparse-core formulation is different.
The old nonextendible nineteen-wire q=9 witness still admits two sparse cores,
so it does not refute the following proposed sufficient statement:

> If no odd-gap five-phase core has a five-colourable crossing graph, the
> fixed clock admits one more wire without changing old pair times or q.

If this extension statement were proved, it would prove global sparse-core
selection. To see this, first obtain the elementary finite ceiling
`N <= 2^((q+1)/2)`: partition q-1 coordinates into adjacent pairs and leave one
singleton. Choose a compatible endpoint bit on each pair as above, and use
the prescribed sign on the singleton. Opposite signs at every pair crossing
make the resulting binary codes injective. Second, failure of every core is
preserved by inserting a wire, since every old core graph remains an induced
subgraph of the corresponding enlarged core graph. Repeatedly applying the
proposed extension statement would eventually violate the finite ceiling.
Equivalently, it would suffice to prove that every inclusion-maximal coherent
clock has one suitable sparse core.

The exact insertion DP supplies a complete finite reachability criterion, but
no argument yet converts its obstruction into a five-colourable sparse core.
In particular, the local interval property of individual DP transitions does
not justify treating whole reachable sets as intervals. This is a new target
for a structural proof, not an established insertion theorem or a Lean premise.

## Related critical-clock experiment

The nineteen-wire height obstruction has optimum doubled period nine. Its
original, canonical zero-upper-bound, and critical-root clocks respectively
admit three, three, and three core/polarity MIS choices. In the critical-root
normalization these are `(0,3,4,5,8)` with reversed signs and `(0,3,4,7,8)` with
either sign. This was checked by exact triangle/arcs, shortest paths, and all
five core MIS codes; see `artifacts/height-obstruction-critical-cores-20261202.json`.

A separate directed delete/reinsert search recomputed a critical-root clock
for each candidate before evaluating every sparse five-core. Over 240 seconds
it checked 4,370 distinct nineteen-wire period-nine clocks (405 exchange steps),
with no obstruction found and minimum three core/polarity choices. No conclusion
about all clocks follows. The reproducible local search and output are
`artifacts/search_critical_core_exchange_20261202.py` and
`artifacts/critical-core-exchange-20261202.json`; historical discovery dependencies
are local artifacts. Repeating that unchanged search is not a proof strategy.

## Selection cannot use monotone single-coordinate matching descent

A further exact exclusion is preserved in
`verification/capacity-core-plateau-20261202/`. For the 39-wire period-eleven
clock, define the deficiency of a core as 39 minus the maximum capacity-five
matching size. A connected plateau of fifteen cores has deficiency three.
Its complete boundary under replacement of any one core coordinate has
thirty-seven cores, all with deficiency at least four. Ten zero-deficiency
cores exist elsewhere. Hence even allowing equal-deficiency moves cannot
make a nonincreasing single-coordinate search a universal selection proof.

`scripts/check_capacity_core_plateau.py` independently certifies the matching
optimum at all 77 cores using a partial assignment and a matching Hall bound.
It also checks the entire plateau boundary. No matching solver is in this
checker's trust base. This excludes a local descent argument only; selecting
a core globally, changing multiple coordinates, or first retiming remain open.
The result is outside the Lean chain and does not change original coverage.
