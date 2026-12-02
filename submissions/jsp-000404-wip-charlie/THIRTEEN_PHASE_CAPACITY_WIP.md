# Thirteen-phase split capacity: finite proof found, Lean connection pending

2026-12-02. This continues the verified eleven-phase branch. The original
problem is still incomplete: the current imported Lean chain proves the lower
bound through N=80, and general B remains open. The new finite argument below
would supply B(6) after its complete Lean verification and geometric transport.
It would extend the original lower bound through N=160, not solve arbitrary N.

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

Together these give `17 + 63 = 80` for the coherent thirteen-phase row model,
provided all finite certificates and the stated model correspondence are
verified. The independent checker below verifies both the CNF premises and
the RUP derivations; the Lean semantic connection remains unfinished.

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
below are recovery anchors. The independent checker has passed on both
complete inputs; no Lean capacity theorem is claimed yet.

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
  72,486 RUP additions. Its synchronous run is pending; do not infer its
  success from the ten/twelve probe. Source: `ThirteenEightProbe.lean` in the
  same bundle; live log: `artifacts/thirteen-eight-synchronous-20261202.log`.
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

Remaining semantic obligations: kernel-check the eight-row refutation;
formalize all row exclusions (including the six-row propagation trace);
verify cover/counter semantics and the reduced initial-clause maps;
transport the coherent-row bound to the original planar configurations.

The larger all-four-core master timed out after 240 seconds and was not
restarted unchanged. Splitting by occupied length plus the stronger six-row
propagation produced the two refutations above. Merely choosing a phase with
fewest events or imposing a proper MIS core remains excluded by earlier exact
counterexamples.
