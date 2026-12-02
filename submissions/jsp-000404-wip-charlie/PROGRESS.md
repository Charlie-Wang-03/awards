# JSP-000404 progress

2026-12-02 independently checked finite advance: shared-phase conditional
integer duals and a retained RUP refutation now exclude 86 coherent C15
three-hole rows. The full standard-library replay passes, including every
geometric premise and counter clause. See `verification/fifteen-three-hole-20261202/`.
The general profile remains open; complete Lean transport of this finite
bound is pending. `IntegerDualBound.weighted_upper_bound` is kernel-checked
with standard three axioms. Original Lean coverage is unchanged, with first
gap N=161. Do not treat a propositional refutation alone as geometric transport.

The retained 45,495-step propositional refutation has now passed Lean kernel
reconstruction with only `propext`. C15 order, coherent rows, maximal extension,
projected-third exclusion, phase symmetries, and the general weighted counter
have also built successfully. Concrete conditional-dual interpretation remains
unfinished, so this does not yet improve the original Lean interval.

2026-12-02 forbidden-core refinement: `CoreDoubleStarCut.lean` proves the
universal Boolean double-star counting inequality with only the standard
three axioms (focused build passed). The geometric core premise is explicit;
this adds no original capacity theorem. Stronger core-local moment models
still report numerical target-86 feasibility, including complete proper-subset
distributions for all 33 known core orbits. These numerical findings are not
proofs; see `MOMENT_CAPACITY_RESEARCH_20261202.md`. Original coverage and the
first unresolved N=161 are unchanged.

2026-12-02 stronger exact route exclusion: the same finite three-hole C15
moment model at N=86 has a rational feasible point whose full 550-by-550 moment
matrix is positive semidefinite. The independent standard-library replay
checks all linear constraints and an integer Gram/residual certificate.
See `verification/psd-moment-obstruction-20261202/` and
`MOMENT_CAPACITY_RESEARCH_20261202.md`. Thus this specified degree-two model,
even with all square-nonnegativity constraints, cannot prove 85. It is not an
original counterexample or a new Lean result; general B remains open.

2026-12-02 exact relaxation obstruction: a denominator-ten moment assignment
passes the complete symmetry-closed degree-two model for 86 three-hole C15
rows, but an integer square evaluates to -4776340/10. The standard-library
checker in `verification/pair-moment-obstruction-20261202/` passes. This shows
that the specified linear relaxation is insufficient and that the point is
not realizable; it proves neither a larger row family nor the desired bound.
The original Lean theorem chain is unchanged.

2026-12-02 profile falsification follow-up: the row-constrained insertion
algorithm in `scripts/check_hole_profile_insertion.py` passed 120 exhaustive
small cases and replayed all retained final clocks. Its finite exchanges found
no counterexample to the proposed h=3/h=5 bounds; this is not a universal
proof. See `verification/hole-profile-insertion-20261202/`. The original Lean
ranges and the first unresolved N=161 remain unchanged.

2026-12-02 general-route candidate: `HOLE_PROFILE_RESEARCH_20261202.md` proposes
the componentwise bound `2*choose(n,h)+choose(n-1,h-1)` for coherent maximal
rows of period `2n+1` with odd hole count `h`. Summing would give general B,
but the bound is unproved. The sharp construction's histogram has a direct
binary-transition count, and 94 retained clocks give no counterexample.
Independent catalog/premise/RUP checking now certifies the small h=3 bounds
11 at q=9 and 26 at q=11. These refinements have not entered Lean; the
verified original ranges below are unchanged. See `verification/hole-profile-20261202/`.

2026-12-02 fifteen-phase positive bound (focused Lean build passed): an
independently checked rational cover of all 1,366 maximal C15 rows has total
weight 677/4. Its disjoint occupied-length groups give the integer bound
3+63+87+15=168. The original-plane consequence is now the full extremal
formula for 169<=N<=256, leaving 161..168 unresolved. The 3,303-job focused
build passed, and both top-level original theorems report only the standard
three axioms. The imported research closure audit passed: 70 modules, 1,264
declarations, zero failures, including private declarations and transitive
dependencies. See
`verification/fifteen-phase-cover-20261202/` and the new
`OriginalFifteenPartialResult.lean`. The discovery LP is
not a proof dependency; a standard-library exact rational checker passes.

2026-12-02 capacity-selection exclusion: the preserved 39-wire clock has a
15-core plateau of exact matching deficiency three. Every one-coordinate exit
has deficiency at least four, although ten feasible cores exist elsewhere.
The independent `scripts/check_capacity_core_plateau.py` passes all 77 optimum
certificates and the complete plateau boundary. Thus monotone local matching
descent, including equal-cost moves, cannot supply general core selection.
See `verification/capacity-core-plateau-20261202/`. The original Lean bounds
are unchanged; no new universal lemma has been proved in this audit.

2026-12-02 critical-graph audit: two disjoint tight cycles at exact optimum 9/2
were independently certified for the actual twenty-point affine example.
This refutes an attempted common-event structural shortcut, including under
planar realizability. See `verification/critical-cycle-separation-20261202/`.
The publication-status audit now also records MathWorld's unresolved-status
wording and the directly fetched Palomar registration of Yoo's partial results;
neither provides a complete general lower-bound proof.

2026-12-02 further reduction: sparse-core capacity-five assignment is strictly
weaker than graph five-colouring. A preserved thirty-nine-wire example has a
valid assignment at a core containing a six-clique. However, checking Hall
expansion only on cube faces is false: an eighteen-wire coherent clock has
sixteen rows confined to three words while all nine face inequalities hold.
The independent `scripts/check_sparse_capacity_allocation.py` passes both
certificates in `verification/sparse-capacity-allocation-20261202/`. Universal
selection of an allocatable core remains open; original Lean coverage below
is unchanged. Earlier Sendov sources remain unread; the publication audit now
records the additional 1993 Mathematica plus and digital-library leads.

2026-12-02 additional research: `SPARSE_PHASE_COLOURING_RESEARCH.md` gives a
written direct capacity implication from a five-colourable odd-gap five-phase
crossing graph plus complementary binary coordinates. This is weaker than
sign-preserving MIS representation and avoids the preserved fixed-MIS and
consecutive-window obstructions in exact finite checks. The independent replay
is `scripts/check_sparse_phase_colouring.py`. Universal core selection, with or
without retiming, remains unproved; no new all-N Lean theorem is asserted.
The finite lower/sharpness coverage below is unchanged.

2026-12-02 general-route correction: a directed exchange search found an exact
nineteen-wire period-nine counterexample to the all-phase six idle-height
colouring conjecture. All 54 prescribed rules fail; independent checking also
verifies arbitrary idle colourings at four phases with active middle colours
fixed. See `verification/idle-height-obstruction-20261202/`. This excludes the
height-uniform restriction, not unrestricted collapse or the original problem.
The stronger independent check excludes all sixteen height assignments at
each phase (144 failures), including unbalanced assignments.

2026-12-02 continuation: `THIRTEEN_PHASE_CAPACITY_WIP.md` records independently
checked finite C13 split refutations giving row-group bounds 17 and 63.
The full CNF premises and RUP certificates passed the standard-library
checker; compressed inputs are retained in
`verification/thirteen-phase-split-wip-20261202/`. Lean catalog completeness
and both propositional refutations have passed (each uses only `propext`).
The eight-row probe required an 8 GiB process limit. The split weighted-cover
facts and the direct thirteen-phase local-time/coherence transport also passed.
All 52 six-row propagation traces and their arbitrary coherent-family bridge
have now passed. Fixed-pair projection soundness and all 26,087 concrete
certificates now passed, including the aggregate theorem. Canonical weighted
counter semantics and the two input histograms passed as well.
The specialized counter budgets and generic semantics for every retained
clause-reference constructor have passed. Exact full formula alignment is
checked in bounded formula-tree pieces, with both full equalities passed. Both
importable refutations passed as well, each depending only on `propext`.
The capacity theorem and full geometry connection have now passed: the
`OriginalOneSixtyCases` target completed all 3,534 jobs with exit zero.
Original lower-bound coverage is now 3<=N<=160, with B(n>=7) unresolved.
The combined sharpness/equality result and umbrella integration also passed:
10,234 incremental Lake jobs, exit zero. The complete imported-closure audit
checked 1,309 modules and 275,495 declarations, including private declarations,
with zero failures and only propext, Classical.choice, and Quot.sound allowed.
The streamed audit log and compressed per-declaration record are preserved in
the C13 verification bundle. The earlier stdout-captured audit was canceled
and is not counted as passing evidence.
`SIDE_GRAPH_COLLAPSE_RESEARCH.md` records a two-SAT sufficient formulation
after the height-uniform failure. Its all-phase existence assertion remains open.
`SENDOV_PUBLICATION_AUDIT_20261202.md` records the user's original PDF,
Sendov's published complete claim, the precise extremal-step gap, and the
still-open public correction issue. No accepted change of prize status is
inferred from that issue.

Workspace update, 2026-11-28: the user confirmed the moved repository
`D:\github-repos\awards` as the current workspace; `D:\awards` no longer exists.
`FIVE_WINDOW_OBSTRUCTION.md` now excludes universal abstract five-window
selection even after any integer retiming of one fixed cyclic incident order.
The independent checker passes. This changes no previously verified Lean
threshold: general B for n>=6 remains the outstanding original obligation.
The same evidence now excludes minimum-event and minimum-active phase
selection via an independently checked nine-wire bad-K5 example.
`MIDDLE_PHASE_COLOURING_RESEARCH.md` records a written reduction to six
colourings of four idle height levels. Its phase-existence assertion remains
unproved; successful finite tests and timed-out SMT queries are not proofs.
The stronger final-proper-core MIS shortcut is now excluded even for one
zero-upper-bound canonical clock; its weaker MIS encoding succeeds. Evidence:
`verification/canonical-proper-core-obstruction-20261128/` and its independent
checker. A thirteen-phase catalog search has started in ignored `artifacts/`:
520 maximal rows, an exact rational covering upper bound 169/2, and locally
incoherent small cores. At that date it had not proved capacity eighty or extended Lean.
After relocation, a focused `lake env lean JSP000404Research/OriginalEightyCases.lean`
run again passed, with only the three standard axioms printed. Its log is
`artifacts/original-eighty-relocation-20261128.log`; this is not a full rebuild.

**INCOMPLETE — family A and original lower bounds through N=160 are kernel-checked.**
Current status: 2026-12-02, Windows. General family B for n>=7 remains open;
the first unresolved original cardinality is N=161. No complete original-problem
theorem or prize submission. The completed eleven-phase source and evidence are
preserved at `9abaaf078c60f8622a3a85e61485350e56a3c2dc`, verified on origin.
The dated continuation sections below retain earlier research status as history.

**Historical full-replay source:** `b24bf60107959020e7b29b6e1263b739509987b0`
on `Charlie-Wang-03/awards:codex/jsp-000404-goal-20261105`. Baseline:
`d7e5c780362d09057102c651427fc1203b9165f2`. Upstream rules were inspected
at `f8801a856529dce27e738c6b305e46d76e7c387c`; main and earlier research
branches are preserved. The evidence commit following the checked source
contains reports, complete audit outputs and an independent Python checker.

## What actually passed

- Lean `v4.34.0`; Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
  Cache restoration passed (8,908 files). The full replay started and ended
  at the same clean source commit. All ten dependency checkout SHAs and
  tracked trees passed both endpoint checks. This used the local Lake cache.
- All seven targets built: the umbrella (9,933 jobs), separate admitted
  WIP (3,853), four canonical-order targets, and `OriginalUpperBound` (3,243).
  Projection/instance binders, whole-cube equalities, import collisions and
  finite arithmetic certificate checks were repaired without dropping imports.
- Umbrella axiom audit: **1,008 modules / 10,619 declarations / 0 failures**.
  Separate WIP audit: **451 / 4,238 / 1 failure**. Precisely
  `ProjectionOrdered.planar_lower_branch_dyadic_capacity_admitted_wip`
  depends on `sorryAx`. The strict scanner finds one executable `sorry` at
  `PlanarLowerBranchProofAdmittedWIP.lean:935`. Replay exit **1** is correct.
  The umbrella does not import the admitted root; 691 local modules are
  outside the umbrella. No whole-source-tree or original-theorem PASS is inferred.

[Full verification and reproducible commands](verification/windows-20261105/README.md).
From this project directory: `.\scripts\replay_research_windows.ps1 -Threads 2 -SkipCache`
after `lake exe cache get`. The raw run is `artifacts/replay-20261104-222505/`.

## Mathematical status

The original statement quantifies over injective enumerations of N ordinary
planar points, N >= 3. It uses the unoriented angle at the middle of three
pairwise distinct points.
`original_sharpness_allN` proves the epsilon-sharpness half for every such N.
The statement correspondences to finite sets and the actual geometric
extremum are also proved. This branch of the DAG first passed at
`3acbdd0ad52bebb3dd43dd86d380bf04a6eeb984` and passed again in the full
replay. [Written proof](SHARPNESS_CONSTRUCTIONS.md);
[attribution](EXTERNAL_PROOF_ATTRIBUTION.md). The construction is prior work:
superpilot69/ChatGPT 6 Astra, with aznikline's all-N packaging pinned at
`cbfbbef188f5f98eead6045d7c3548de3c1b701a`.

**Remaining root obligation:** `∀ N, 3 ≤ N → OriginalLowerBound N`.
The first exact unweighted family is now proved for every n >= 1. A strict
cap at (1-2/(2n+1))*pi implies cardinality <= 2^n for every finite injective
planar configuration. `PlanarFirstThreshold` closes the actual-point chain
through continuous projection curves, one/two-turn simple cycles, integer
retiming and signed-band packing. `OriginalFirstBranch` proves
`OriginalLowerBound 3` and the exact first branch of the original formula.

The general family B says that a strict cap at (1-1/(n+1))*pi implies
cardinality <= 5*2^(n-2), for n >= 2. Its n=2, n=3, n=4, and n=5 cases are now
proved by the five-, seven-, coherent nine-, and coherent eleven-phase capacities.
The general n>=6 proof remains open; the first unresolved original cardinality is 81.
The older weighted
lower-strip payment route also remains conditional,
but family A no longer depends on that route. The source's arbitrary-centre
induction still supplies neither missing weighted theorem.
[Exact premises, alternatives and sources](PROOF_DAG.md).

## Excluded routes and resumption condition

- [Four-centre witness](UPPER_FOUR_CENTRE_COUNTEREXAMPLE.md): mass 10 violates
  the printed strengthened maximum 9, but respects the original cap 10.
- [Fixed-t deletion](COMPENSATED_DELETION_HARD_STOP_2026-09-20.md) and
  [unchanged-subset recursion](WIDTH_DROP_PARTITION_COUNTEREXAMPLE.md) fail
  without extra hypotheses. The latter has a written realization for every
  3<t<4 and every t>4; the 16-word checker covers 65,536 colourings. Neither
  witness excludes a reduction proved only for a hypothetical minimal
  overweight configuration. These geometric counterexamples are not Lean theorems.
- [Phase certificates](FULL_BAND_PHASE_COUNTEREXAMPLE.md) exclude the
  one-full-vertex and completion-mass shortcuts. An independent rational
  recheck of a [published 21-row arc model](https://github.com/jerrylijize1224-star/jsp404-lean-partial/tree/09b2ee9cab2da6ca977f682f1c8359b5e90d13d0)
  excludes an upper-strip argument based only on row diameter and pairwise
  antipodal compatibility: every pair passes, but one triple is nonrealizable.
  Its reported exact finite values are credited to that project and were
  not kernel-replayed here. Public #5131 still assumes `GeometricCertificates`
  for the general lower bound. None of these results proves the two families.

A useful next input is a checkable arbitrary-centre derivation, or a direct
proof of the two unweighted thresholds using genuine cross-triangle geometry.
For the deletion approach, the specific test is a non-losing fixed-t deletion
on **overweight** configurations, not arbitrary safe ones.
There is no qualified catalog PR, award claim, or change to eligibility.

## Direct unweighted continuation — 2026-11-05

The two unweighted families A and B are the targets; the six-source
payment is one earlier sufficient route. No Lean source changed after
the verified `b24bf60107959020e7b29b6e1263b739509987b0` in this round.
`040c691e903b2d845732914a1a17eb2cb1c0c0fd` records the earlier replay
and evidence, not a second source replay.

- [Affine certificate and narrow-view bound](UNWEIGHTED_AFFINE_THRESHOLD.md):
  for any given set of at least five points with no collinear triple,
  failure of its entire affine class to meet a strict cap above 90° is
  witnessed by at most three actual angles on at most nine points. For
  each target it remains to force such a certificate at its first
  forbidden cardinality. For A an observer's cone of aperture λ/2
  contains at most 2^(n−1) other points; the bound is attained and
  rules out a two-part narrow-view split in a putative counterexample.
- [Wide-sector counterexample](UNWEIGHTED_SECTOR_COUNTEREXAMPLE.md):
  for every n≥64 an ordinary set strictly satisfying A's angle
  hypothesis has a triangle in every open direction interval of width
  π/n. Even a partition into n triangle-free intervals of unequal widths
  need not exist. The construction has fewer than 2^n points.
- [21-row projection cycles](UNWEIGHTED_ROW_CYCLES.md): at least four
  prescribed rows must be discarded, so no 18 of this fixed model are
  simultaneously realizable. Its obstructed quartet has four individually
  realizable triples. This does not exclude an arbitrary 21-point set.

The [exact checker](scripts/check_unweighted_thresholds.py) verifies four
affine optima on historical examples, both saturated narrow views and
all 1,680 angles in a 16-point A(4) check, and five cycles in the pinned
archive. The general arguments above are written proofs, not Lean
theorems. Neither unconditional all-n cardinality bound is proved.

## Narrow-observer continuation

`e2168310a609cdbc29e987da325856b7e23a87b0` was verified as the clean initial
HEAD, with parent `040c691e903b2d845732914a1a17eb2cb1c0c0fd`; its exact checker
was rerun successfully. That commit and all earlier history are preserved.

[Narrow observer capacity](NARROW_OBSERVER_CAPACITY.md) derives a common
direction interval of width at most pi-3*lambda for points seen narrowly from
both ends of a base edge. Lean checks prove the ordered-direction statement,
the actual coordinate-geometric finite-set bound, and the weighted result for
explicit private-direction families, with standard axioms only. The written
gap construction identifies these families with the old centre exponents,
giving the lower weighted bound when a top-exponent centre exists and the upper
weighted bound when two top-exponent centres exist. That `centreExponent`
connection remains to be formalized. The no-top lower cases and zero/one-top upper cases
remain open. The independent affine audit also confirms fixed-orbit attainment
and explains why positive active-trace balance implies a global optimum.

One-top upper ordered-direction experiments at delta=0.99 returned UNSAT for
the first forbidden residual sizes for n=2,3,4, SAT at residual size 12 for n=4,
and timeout for n=5. These are solver outputs with no Lean proof.

The [separate-affine-map recursion](AFFINE_PARTITION_OBSTRUCTION.md) has now
been refuted at t=23/5 by twenty integer points. All 3,420 parent-angle checks
pass exactly. For each bipartition, 296 rational matrix certificates force an
angle above the child cap in one part's entire affine orbit. The independent
checker exhausts all 524,288 complementary colouring classes. The scalar trace
inequality is formalized separately; the full counterexample's Lean geometry
is pending. The original lower bound remains open. The next live mathematical
target is the one-top upper ordered-direction conjecture and its weighted form.

## Cyclic projection-wire continuation

The paragraphs below record the successive checkpoints before the completed
family-A chain described at the end of this section.

Checkpoint `7091e8ca0f0f1e23d7ad3aead1842dd9ad116fab`, including the preserved
e2168310 history, was pushed and verified against the tracking and remote SHAs.

The [cyclic-wire route](CYCLIC_WIRE_RETIMING.md) gives a proposed general
derivation of threshold A. Its projection graph lies on a reflected strip.
A simple directed cycle would have one or two turns, forcing half-integer
retiming. Integer-band signs then give the dyadic bound. Three new Lean
modules verify the disjoint-path return argument, loop erasure, graph
potentials, and exact half-grid rounding with the graph hypotheses explicit.
The actual projection-graph construction, simple-cycle path extraction, and
incident-sign coding bridge remain to be assembled in Lean. No unconditional
all-n A theorem has yet been kernel-checked. Family B remains mathematically open.

The [direction-order note](DIRECTION_ORDER_RESEARCH.md) also gives an exact
21-row integral-grid obstruction. Each triple is separately realizable after
a small arc expansion, and every unconditional forced-projection graph is
acyclic. A conditional four-cycle excludes joint realization of the twelve
three-arc rows. Its checker and written proof are retained, with full Lean
geometry pending. The standard-library cyclic checker verifies 61 exact
retimings and all 78,268 simple cycles in its selected small examples.

Current verification is scoped in
`verification/cyclic-wires-20261105/README.md`. The earlier full umbrella audit
continues to refer to its recorded immutable source.

The subsequent `IntegralWireCapacity` module kernel-checks integer retiming
and the modular signed-band injection into n-bit words. `DirectionCutOrder`
kernel-checks the moving cut order, adjacent crossing endpoints under strict
betweenness, and reversal between the initial and final cuts. These are
standalone checked modules at this stage. The remaining A bridge consists
of building the cyclic event graph, extracting its one/two-turn simple cycles,
and deriving its local incident-gap inequalities. Family B remains open.
The focused evidence is in `verification/integral-wire-20261105/`.

The next four standalone modules now construct the consecutive-event graph,
prove its connectivity, derive all local gap conditions from integral cyclic
delays, and apply the dyadic code. `OrderedDirectionWires.card_le_two_pow_of_winding`
is the concrete DirectionData reduction. Its remaining premise is that every
nonempty simple cycle of this constructed graph has winding one or two.
`ProjectionStrictWireDirections` proves the local injectivity needed to use
that graph for actual planar AngleCap data. The winding theorem remains open
in Lean, so the all-n A conclusion is still a proof candidate. Focused
verification is recorded in `verification/ordered-wire-20261105/`.

For B, [unit-interval collapse](UNIT_INTERVAL_RETIMING_RESEARCH.md) is a new
unproved induction candidate. A [nine-wire exact obstruction](FORCED_INTERVAL_COMPRESSION_COUNTEREXAMPLE.md)
rules out requiring all crossings in the collapsed interval to be
bichromatic for every fixed schedule. It covers every real phase by exact
affine threshold checks and exhausts all 512 colourings per phase case.
The freely coloured collapse works on that same schedule. The original
upper-strip bound and the free-colour induction remain open.

## Completed first-threshold chain

The continuation after `58f97b1b249c95f1e14ba76b40912350d29af6fa` closes all
geometric premises for actual planar points. `WireCurveTrace` pastes the
actual continuous antiperiodic curves while retaining a half-open arrow
occurrence for every trace point. `WireCurveEmbedding` derives separation
of arrow sources from sorted local events and complete pair-crossing data.
`SimpleWireCycle` uses the nodup vertex list to identify repeated occurrences.
`PeriodicCycleOrder` then forces the winding to be one or two.

`ProjectionWireCurves` proves the exact trigonometric crossing equation.
`OrderedDirectionCurves` applies it to the existing forward polar lift.
`PlanarFirstThreshold` has no geometry, winding, colouring or payment premise
beyond the ordinary point injection and the stated angle cap. Its strict
threshold theorem includes empty and small finite types and all planar
degeneracies. Finite strict-cap slack is proved separately and used explicitly.

`OriginalFirstBranch` matches the audited formula and proves its complete
first branch and N=3. The umbrella now imports this chain. Focused verification
is recorded in `verification/first-threshold-20261105/`. The earlier full-root
audit remains historical evidence at its recorded source.

Continue research on family B. The stronger fixed-schedule interval-colouring
shortcut remains excluded by the nine-wire certificate. A freely coloured
collapse, a prior-retiming version, or a different upper-strip invariant
remains available for investigation.

The latest B continuation studies a sign-preserving encoding by maximal
independent sets of a triangle-free graph on 2n+1 half-grid coordinates.
The Hujter–Tuza extremal count is exactly 5*2^(n-2). After successful finite
tests, a targeted search refuted the fixed-schedule form on nine coherent
wires at period 7/2. An independent exact checker excludes every triangle-free
graph under all 128 coordinate-polarity choices. A canonical retiming of the
same order restores a five-cycle-plus-edge encoding. The remaining candidate
must therefore select a retiming. Its construction remains open. The
formulation, exact obstruction and repair, excluded local-gap and convex-hull
shortcuts, and next obligation are recorded in
`HALF_GRID_INDEPENDENT_SET_RESEARCH.md`.

The selected-retiming investigation now has a written local criterion for
the canonical clock, based on outgoing tight arcs and odd phase increments.
Targeted fixed-schedule failures at N=17, q=9 were repaired in 200 tested
arrays, yielding four distinct canonical row arrays. The canonical constrained
countersearch returned UNSAT at N=9, q=7 and timed out at N=17, q=9. These
solver results and the written criterion remain outside the Lean chain.

Requiring a straight-line separator is also excluded for independent child
retimings. The retained twenty-point witness has 190 such partitions, and
every one has an exact obstructing child cycle at width 18/5. An unrestricted
ten-plus-ten split remains feasible. The independent checker is
`scripts/check_projection_partition_retiming.py`.

Critical-root potentials now provide a second precise clock selection rule.
Tight root paths and a critical cycle certify their attainment and period
optimality. Exact eleven-wire and seventeen-wire examples exclude restricting
the MIS core to five consecutive coordinates, even for this selection rule.
Both admit sparse five-coordinate cores. The independent replay is
`scripts/check_critical_clock_core_obstruction.py`, with evidence under
`verification/critical-clock-core-20261105/`. A written matching simplification
reduces cyclic pair-deletion encodings to the retained odd core and its odd
cyclic gaps. The arbitrary-configuration representation remains open.

## Small odd-phase capacities — 2026-11-05

`SmallOddWireCapacity`, `OddWireSchedule`, and `PlanarSmallOddThresholds`
prove unconditional capacities three and five at strict caps pi/2 and
2*pi/3. `SevenPhaseCapacity` kernel-checks a 42-position binary covering
certificate: each proper partial seven-cycle colouring extends at least
four positions. Disjoint support therefore bounds separated rows by ten.
`PlanarSevenPhaseThreshold` connects that count to every actual configuration
with strict cap 3*pi/4. `OriginalSmallCases` matches the exact original formula
and proves `OriginalLowerBound N` for all 3<=N<=20.

The focused build passed with 3,261 jobs. The imported research closure has
53 modules / 940 declarations / zero unexpected transitive axioms. Every
collected axiom is `propext`, `Classical.choice`, or `Quot.sound`. The updated
umbrella file also compiles. The proof and evidence are
`SMALL_ODD_THRESHOLD_PROOF.md` and `verification/small-odd-thresholds-20261105/`.
Family B for n>=4 and the full original goal remain open.

## Coherent nine-phase capacity — 2026-11-05

The nine-phase branch now proves family B at n=4. Every maximal proper C9
row has a two-position support in an explicit 42-word cover. Separation
gives cardinality at most 21. Saturation forces one of two five-row cores,
via an explicit Boolean case-split proof; triple phase coherence rules out
both cores. This yields capacity twenty. The crucial geometric bridge
retains original pair-direction betweenness through monotone integer
retiming and then reduces it to the phase-order predicate.

`PlanarNinePhaseThreshold` consequently proves the unconditional 4*pi/5
threshold for all finite injective planar configurations.
`OriginalFortyCases` proves every original lower bound for 3<=N<=40.
Family B for n>=5 remains open; the first unresolved original N is 41.

The focused build passes with 3,272 jobs, the transitive imported-closure
audit passes with 64 modules / 1,088 declarations / zero failures, and the
updated umbrella file compiles. The independent finite checker enumerates
all partial rows and all saturated families; all three generated Lean
sources reproduce byte-for-byte. See `NINE_PHASE_CAPACITY_PROOF.md` and
`verification/nine-phase-threshold-20261105/`. This is a research checkpoint,
not a complete original-problem solution or prize submission.

## Eleven-phase work in progress — 2026-11-06

The next target is B at n=5, corresponding to cardinality at most 40 under a
strict 5*pi/6 angle cap. This target is **not yet proved**. Computation found
198 maximal proper C11 rows and 132 binary covering words with integer weights
2, 3, or 6. The weights total 506 and each row covers weight exactly 12.
Pairwise separation gives disjoint support. If there were 41 rows, the uncovered
weight would be 14. The 22 weight-two words can only be covered by rows with
six occupied coordinates, six such words per row. Disjointness forces exactly
three such rows and leaves four weight-two words uncovered. The remaining
uncovered weight is six. A parity argument for the other weight-six orbit
forces all 22 of its words to be covered.

An exploratory finite search then refutes the residual saturation constraints
using 66 three-row and 22 five-row phase-order obstructions. The explicit
CNF/LRAT pair has been converted into an ordinary Lean theorem by
`ElevenPhaseLRAT`; it uses only `propext`. `ElevenPhaseCores` independently
kernel-checks the corresponding finite coherence obstructions using only
standard axioms. The structured CNF, its propositional semantics, the unary
counter interpretation, the conditional packing contradiction, and the
disjoint-cover counting theorem have also built individually. The remaining
links from actual coherent row families through these conditions are unfinished:
`ElevenPhaseCountTransport` has build errors, `ElevenPhaseObstructionSets` is
unbuilt, and catalog completion was interrupted at the user's pause request.
The later original-point bridge is unbuilt and imports a capacity module that
does not yet exist. The umbrella does not import this incomplete chain. The
integer modulo-11 order bridge `ElevenPhaseOrder` has built. No complete
eleven-phase or general family B theorem is claimed.

The cut-shortening route remains another unproved candidate. For integer event
times and integer period, every fixed-colouring constraint is affine between
successive integer cuts with integral endpoint values and slope at most one in
absolute value. It follows that if a real cut works, its two neighbouring
integer cuts work. This exact observation reduces the proposed cut search to
finitely many phases, but does not prove a colouring exists. The stronger
requirement that all crossings at the middle phase be bichromatic passed the
sampled clocks; the targeted q=9 solver search returned UNKNOWN, so this is
not a theorem. The reproducibility scripts, finite search output, build status,
and exact resume points are recorded in
`verification/eleven-phase-wip-20261106/`.

## Eleven-phase resumption — 2026-11-10

The user explicitly resumed research from `b100a096`. The original paused
checkpoint remains in history. `ElevenPhaseCountTransport` now builds with
unchanged theorem statements: explicit finite-sum rewriting and bounded
simplification fix the four former elaboration failures.
`ElevenPhaseObstructionSets` now builds after correcting the Boolean disjunction
iff lemma. Both focused logs report only standard axioms. The missing
`ElevenPhaseCapacity` and `OriginalEightyCases` now complete the assembled chain.
The focused build passes with 3,295 jobs. The imported-closure axiom audit passes
for 87 research modules and 1,489 declarations with zero failures; only
`propext`, `Classical.choice`, and `Quot.sound` occur.

The new independent standard-library checker
`scripts/check_eleven_phase_capacity.py` passes exhaustive row completion,
support/count data, all 88 phase obstructions, exact structural CNF matching,
and every one of the 3,838 RUP additions ending in the empty clause. This is
complementary finite evidence for the verified Lean chain. The complete written
argument is `ELEVEN_PHASE_CAPACITY_PROOF.md`, with focused verification under
`verification/eleven-phase-threshold-20261110/`. The unconditional ordinary
5*pi/6 threshold is now proved, and `original_lower_three_through_eighty`
covers every original lower bound for 3 <= N <= 80. General B now starts at
n=6; the first unresolved original cardinality is N=81.

General B research continues in parallel on selection of a collapse phase
and selection of a critical-root independent-set representation. Neither
unproved selection principle is assumed by the finite eleven-phase chain.
`UNIT_COLLAPSE_LOCALITY_RESEARCH.md` proves a unique-short-gap reduction and
an exact five-phase local description in ordinary mathematics. A new exactly
checked eight-wire example excludes classifying every fixed-phase colouring
obstruction by a complete bad five-set. These further results are not yet
Lean formalized and do not decide the existential choice of phase.
