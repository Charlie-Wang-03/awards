# C13 finite split certificates and original lower bounds through N=160

This bundle preserves both exact CNFs, their trimmed RUP traces, and the
six-row phase-propagation traces. `manifest.json` gives hashes of the original
uncompressed bytes; gzip timestamps are zero. `independent-check.json` is the
successful standard-library premise-and-RUP check, not a Lean build report.

From the submission directory:

```powershell
python -B scripts/restore_thirteen_phase_split.py
python -B scripts/check_thirteen_phase_split.py --output artifacts/thirteen-independent-check-20261202.json
```

The restore script accepts only these five known basenames, verifies all
hashes before writing, and refuses to overwrite different local files.
The checker needs only the Python standard library and the already tracked
`scripts/check_eleven_phase_capacity.py`; discovery scripts and SAT solvers
are not required for replay. Its finite scope is documented in
`../../THIRTEEN_PHASE_CAPACITY_WIP.md`.

The capacity is 17 eight-occupied rows plus 63 ten/twelve-occupied rows.
Both refutations, every clause interpretation, and the exact full CNF alignment
have passed kernel verification. The complete transport to ordinary planar
sets also passed: all angles strictly below six-sevenths pi imply at most
eighty points. Combined with prior thresholds, this proves every original
lower bound for 3<=N<=160. The all-N problem remains incomplete, starting with
the unresolved second-branch case at N=161.

The early isolated probes (`ten-twelve-probe.log`, `eight-probe.log`) used only
`propext`; the eight-row probe required `-M 8192`, and its earlier 4 GiB run
failed. The actual imported refutations also passed, recorded in
`importable-refutations-build.log`. Exact formula equality is recorded in
`eight-formula-alignment-build.log` and `other-formula-alignment-build.log`.
No propositional probe alone is used as evidence of the geometric result.

## Restoring the actual imported proof inputs

The following transforms retain exactly the initial clauses referenced by
the addition-only proofs and emit a map back to the original clause IDs:

```powershell
python -B scripts/reduce_initial_lrat.py artifacts/thirteen-lengths-8-18-20261202.cnf artifacts/thirteen-lengths-8-18-trim-20261202.lrat artifacts/thirteen-eight-reduced-20261202
python -B scripts/reduce_initial_lrat.py artifacts/thirteen-lengths-10-12-64-20261202-gac.cnf artifacts/thirteen-lengths-10-12-64-trim-20261202-gac.lrat artifacts/thirteen-ten-twelve-reduced-20261202
```

Build `JSP000404Research.CheckedLRAT` with the pinned Lake, then use its
`lake env lean -M 8192` on the eight-row probe, or `-M 4096` on the ten/twelve
probe, in this directory,
with the submission directory as the working directory. These prove only
unsatisfiability of literal finite CNFs. Connecting them to coherent rows
requires the separately proved geometric/finite semantics; it is not
justified by a successful propositional probe alone.

For the complete current source chain, the generated Lean catalog, 204
projected-certificate batches, and formula models are already tracked. After
the restore and two reduction commands above, run from the submission root:

```powershell
$env:LEAN_NUM_THREADS='1'
lake build JSP000404Research.OriginalOneSixtyResult
lake build JSP000404Research
lake env lean verification/thirteen-phase-split-wip-20261202/Audit.lean
```

The project pins Lean 4.34.0, Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`, and the attributed sharpness package
`cbfbbef188f5f98eead6045d7c3548de3c1b701a` in `lean-toolchain`, `lakefile.toml`,
and `lake-manifest.json`. Python generators are not trusted: the kernel checks
their finite constants, clause formulas, and reconstructed proof terms.
No SAT solver is needed to replay the preserved proofs.

The two refutation OLean files alone occupy approximately 2.2 GB locally.
They remain ignored and are not supplied as proof evidence. Rebuilding the
large proofs requires adequate RAM and time. Successful incremental builds
reuse unchanged pinned dependencies; they are not described as clean rebuilds.

`OriginalOneSixtyResult` states both ordinary-point quantifier directions and
the equality `JSP404.alpha N = Jsp404.alphaN N` for 3<=N<=160. The upper
construction is attributed in `../../EXTERNAL_PROOF_ATTRIBUTION.md`; its
external conditional lower theorem is not used. `Audit.lean` inspects every
research declaration in the umbrella import closure, including private
declarations, and permits only `propext`, `Classical.choice`, and `Quot.sound`.
The successful umbrella build completed 10,234 incremental jobs. The audit
checked 1,309 modules and 275,495 declarations, with zero failures. Its
per-declaration output is `axiom-audit.tsv.gz`; `axiom-audit-summary.log`
contains the totals and endpoint types. `verification-summary.json` records
hashes and build scopes. The initial stdout-captured audit was canceled;
the final streamed audit checks the same complete closure and passed.
Excluded historical WIP files are not claimed to be free of admitted statements.
