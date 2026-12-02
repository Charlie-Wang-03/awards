# Thirteen-phase split capacity: original lower bounds through N=160

2026-12-02. This continues the verified eleven-phase branch. The original
problem is still incomplete. The complete finite argument, exact formula
alignment, and geometric transport now pass Lean, supplying B(6) and every
original lower bound through N=160. General B(n>=7) remains open. The combined
sharpness/equality endpoint and umbrella build passed. The full imported-closure
audit checked 1,309 modules and 275,495 declarations, including private ones,
with zero failures; only the three standard axioms were allowed.

## Mathematical reduction

Every proper partial two-colouring of C13 has a maximal extension preserving
all prescribed signs. The maximal rows are exactly the 520 catalog rows:
182 occupy eight coordinates, 312 occupy ten, and 26 occupy twelve. Completing
rows preserves their shared opposite signs and the order of every actual
triple event, by the same extension argument as in the eleven-phase proof.

Use binary words from the rotation/complement orbits of the following masks:

| Mask | Weight per word |
| --- | --- |
| 1171 | 1 |
| 1189, 1331, 1355, 1357, 1363, 1365 | 2 |

Each orbit has 26 words. Every maximal row is extended by words of total
weight exactly four. Oppositely separated rows have disjoint sets of extending
words. The eight-occupied rows use only the 1171 and 1331 orbits, of total
weight 78; all other rows use the remaining orbits, of total weight 260.
Thus these are disjoint parts of the same covering argument.

Two exact finite refutations have now been obtained:

1. An eight-occupied coherent family with at least eighteen rows would leave
   missing weight at most `78 - 4*18 = 6`. Its cover/phase-obstruction CNF is
   inconsistent, giving at most seventeen rows.
2. A ten/twelve-occupied coherent family with at least sixty-four rows would
   leave missing weight at most `260 - 4*64 = 4`. Its analogous CNF is also
   inconsistent, giving at most sixty-three rows.

Together these give `17 + 63 = 80` for the coherent thirteen-phase row model.
All finite certificates and the model correspondence have now passed kernel
verification. The independent checker below separately verifies both the CNF
premises and the RUP derivations; it is not used as an unproved Lean premise.

The known eighty-wire construction has 17 eight-occupied and 63 other catalog
extensions, so both group bounds are attained together in the finite model.
Its local exact clock is `artifacts/thirteen-sharp-eighty-clock-20261128.json`,
generated from the already-attributed three-root sharpness construction.

## What changed the search

All 17,576 enumerated three-row and 625,560 minimal projected four-row
obstructions were checked outside Lean. They did not by themselves exclude
81 rows. The eight-occupied bound additionally uses five-row projected cores.
The ten/twelve bound needs the six-row core `(61,69,125,151,163,175)` and its
52 individually checked rotation/reflection/complement images.

The six-row core is not detected by just intersecting the original one-third
restrictions on a fixed pair. Instead, repeatedly delete pair phases that
have no coherent supporting triangle assignment in the current domains.
Every deletion preserves every possible coherent global phase assignment;
eventually a triangle has no possible assignment. Its 52 stored traces have
322 deletion steps in total, replayed independently using all six total orders.
This propagation is a finite proof, not an assumption of global realizability.

## Exact evidence and current engineering status

The proof inputs are preserved as deterministic gzip files with byte hashes
in `verification/thirteen-phase-split-wip-20261202/`. The raw artifact names
below are recovery anchors. The independent checker has passed on both complete
inputs. The capacity and geometric chain subsequently passed too, as recorded
at the top of this note.

- `artifacts/thirteen-lengths-8-18-20261202.cnf`: 43,512 clauses.
- `artifacts/thirteen-lengths-8-18-trim-20261202.lrat`: 72,486 RUP additions,
  4,138,739 hints; independent RUP replay passed.
- `artifacts/thirteen-lengths-10-12-64-20261202-gac.cnf`: 14,500 clauses.
- `artifacts/thirteen-lengths-10-12-64-trim-20261202-gac.lrat`: 37,850 RUP
  additions, 2,499,701 hints; independent RUP replay passed.
- `artifacts/thirteen-six-row-gac-certificates-20261202.json`: explicit six-row
  domain-deletion traces and final empty triangles.
- `scripts/check_thirteen_phase_split.py`: standard-library checker which
  independently enumerates maximal rows, verifies the weighted cover, checks
  every row-exclusion clause by sound phase propagation, reconstructs every
  coverage/counter clause, and replays both RUP certificates. It imports only
  the existing standard-library generic RUP checker, not discovery scripts.
- `artifacts/ThirteenLRATProbe.lean`: isolated kernel probe for the second
  propositional refutation. **Now passed**, with 37,850 RUP additions and
  axiom dependency only `propext`; the Lean command exited zero. The preserved
  source and log are `verification/thirteen-phase-split-wip-20261202/ThirteenTenTwelveProbe.lean`
  and `ten-twelve-probe.log`. The reduced CNF has 8,326 initial clauses.
  `scripts/reduce_initial_lrat.py` reproduces the exact used-clause subset.
  Earlier reconstructions exceeded 4 GiB: one large proof, named clauses,
  and named formula subtrees with asynchronous declaration checking. They
  are failed attempts, not accepted theorems. The successful implementation
  uses formula-subtree abbreviations with correct reducibility heights and
  **synchronous** kernel checking. Prior asynchronous progress counters only
  counted submitted declarations and did not establish completed checks.
- The eight-occupied isolated probe has 21,514 retained initial clauses and
  72,486 RUP additions. Its synchronous 4 GiB run failed with a kernel memory
  error after the 40,000-step progress marker. No final theorem was produced.
  After checking host memory availability, the 8 GiB process-limited rerun
  **passed**, with exit zero and only `propext` in its axiom audit. Source:
  `ThirteenEightProbe.lean`; preserved log: `eight-probe.log` in the bundle.
  These remain propositional refutations, not a completed coherent-row bound.
- `ThirteenPhaseData.lean` and `ThirteenPhaseMaximal.lean`: focused Lake build
  **passed**, including `catalog_completion` and maximal extension. Printed
  axiom dependencies are only `propext`, `Classical.choice`, `Quot.sound`.
  Log: `artifacts/thirteen-maximal-build-20261202.log`. This verifies catalog
  completeness, not the capacity-80 refutation or geometric transport.

Run the comprehensive independent check from the project root:

```
python -B scripts/check_thirteen_phase_split.py --output artifacts/thirteen-independent-check-20261202.json
```

The raw generators/searches are `artifacts/thirteen_length_probe_20261202.py`
and `artifacts/thirteen_phase_gac_20261202.py`, together with the Nov28 C13
catalog/cover and core searches. The fully normalized source generator and
all necessary finite input data must be retained before a reproducible final
Lean checkpoint can be claimed.

Remaining semantic obligations: verify the exact retained-clause formula alignment;
transport the coherent-row bound to the original planar configurations.

`PhaseDomainPropagation.lean` now proves preservation of every global solution
under an unsupported triangle-phase deletion, preservation under a valid list
of deletions, and contradiction from a final empty triangle relation. It has
passed with only the standard three axioms. The generated
`ThirteenPhasePropagationBounded.lean` instantiates this invariant on the 52 preserved
six-row traces; all finite traces and final contradictions have now passed.
`ThirteenPhaseSixCore.lean` has also passed, transporting these contradictions
to arbitrary actual shared/coherent catalog-row families, including the
existential row-witness wrapper `six_core_rows_not_coherent`. This uses the
phase-independent `ElevenPhase.OrderedPhases` relation only, not the eleven-
period geometric transport theorem. The C13 geometric bridge remains separate.

`ThirteenPhaseCover.lean` has passed: the group weights are 78 and 260,
each row's support weight is four, each support belongs to its designated
group, and disjoint supports give the exact missing-weight identity.
`ThirteenPhaseOrder/Rows/Coherence/Schedule.lean` have also passed, constructing
coherent thirteen-phase rows directly from the corresponding local integer
time bounds, preserving every incident event. This construction assumes no
capacity theorem. The logs are `cover-build.log` and `schedule-build.log` in
the bundle. The original N<=80 chain remains the current completed endpoint.
`ThirteenPhaseCounting.lean` derives the missing-weight budgets 6 and 4 from
the actual weighted cover, with group sizes at least 18 and 64 respectively.
`ThirteenPhaseCatalog.lean` connects shared opposite row entries to mask
separation and proves disjointness of their covers. Both passed; see
`counting-build.log` and `catalog-bridge-build.log`.

The bounded-domain implementation replaces a search over the full phase cube
by three bounded Finset quantifiers. Its equivalence and concrete certificate
checks passed with only the three standard axioms. The slow direct and
phase-first prototype runs were explicitly canceled after this success, not
counted as passed checks. The retained successful log is
`six-row-propagation-build.log` in the verification bundle.

`ThirteenPhaseProjectedCore.lean` proves soundness of a fixed-pair projection
certificate for arbitrary coherent row families. The generator
`scripts/generate_thirteen_projected_certificates.py --all` discovers 26,087
certificates for all retained two-through-five-row clauses and emits 204
kernel-checkable batches. All 204 batches and their aggregate theorem now
passed: all 26,087 concrete certificates are kernel checked. The independent
JSON discovery is not itself trusted. Log: `all-projected-certificates-build.log`.

`WeightedMissingCounter.lean` and `WeightedMissingCount.lean` passed: the
canonical valuation satisfies the generic sequential-counter clauses, and
its prefix count equals the sum of missing slot weights, using exact input
fiber multiplicities. `ThirteenPhaseCounterData.lean` has passed both C13
input histograms (78 inputs on 52 slots, 260 inputs on 130 slots). The exact
CNF clause/model connection and final geometric capacity result have now passed.

The specialized `ThirteenPhaseCounterBounds.lean` has passed both counter
budgets from the disjoint support hypothesis. `ThirteenPhaseCNFSemantics.lean`
has passed the projected, six-row, and cover clause interpretations.
`ThirteenPhaseProjectedLookup.lean` supplies a total lookup whose fallback is
itself a checked obstruction; `ThirteenPhaseClauseReferences.lean` proves
soundness of every interpreted clause reference. Out-of-range counter indices
return a tautology. Thus no index generated by Python can introduce an
unproved premise. Both generated formula-equality checks have passed; the
combined `ThirteenPhaseCNFModel.lean` imports them without an additional premise.

Both refutations have also passed as importable Lake modules
`ThirteenPhaseEightRefutation` and `ThirteenPhaseOtherRefutation`, with only
`propext` in each audit and exit zero. The retained log is
`importable-refutations-build.log`. Their local ignored OLean files total
about 2.2 GB; these generated binaries are not uploaded. The successful
propositional checks alone do not establish the row capacity; the separately
verified semantic chain below supplies that implication.

`ThirteenPhaseExtension.lean` has passed the simultaneous maximal-row
completion theorem: the catalog coding is injective, preserves all prescribed
shared phases and every coherent triple, and gives pairwise disjoint supports.
It has no assumed capacity bound. This supplies the geometric-to-finite-row
interface used by the completed formula and packing proofs.

The downstream sources `ThirteenPhasePackingLogic`,
`ThirteenPhaseCapacity`, `ThirteenPhaseScheduleCapacity`, `OrderedThirteenPhase`,
`PlanarThirteenPhaseThreshold`, and `OriginalOneSixtyCases` have been written.
All six passed in the successful 3,534-job build. The new
`OriginalOneSixtyResult` combines the finite-range lower bound with the
attributed all-N epsilon construction and states equality with the genuine
geometric extremum. Its umbrella integration passed 10,234 incremental Lake
jobs. The full audit passed with only propext, Classical.choice, and Quot.sound.
Its 275,495 per-declaration results are retained as `axiom-audit.tsv.gz`; the
summary and exact endpoint types are in `axiom-audit-summary.log`.

A monolithic alignment probe for the 2,654 retained structural clauses of the
other-row CNF exhausted a 4 GiB kernel memory limit; this failed check is not
accepted evidence. A 65-clause actual formula subtree then passed direct
definitional equality at the same limit. The full generated CNF model now
uses the original balanced formula tree, checks leaves of at most 128 clauses,
and composes their equalities by congruence. The larger monolithic `rfl`
experiment was canceled after the bounded-subtree success. Full alignment
has now passed; no clauses or proof obligations were removed. The eight-row
alignment took 332 seconds and the other-row alignment took 781 seconds.
The two cases now live in separate `ThirteenPhaseEightCNFModel` and
`ThirteenPhaseOtherCNFModel` modules so that they can be checked independently.
The aggregate certificate proof needed an `or_assoc` normalization fix;
the corrected aggregate build passed. The earlier failed aggregate is not
counted as successful evidence.

The larger all-four-core master timed out after 240 seconds and was not
restarted unchanged. Splitting by occupied length plus the stronger six-row
propagation produced the two refutations above. Merely choosing a phase with
fewest events or imposing a proper MIS core remains excluded by earlier exact
counterexamples.
