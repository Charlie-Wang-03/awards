# C13 finite split certificates — unfinished Lean connection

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
Both refutations passed kernel reconstruction; see `ten-twelve-probe.log`
and `eight-probe.log` (exit zero, only `propext` in each). The eight-row
probe used `-M 8192`; its earlier 4 GiB run failed. The semantic connection
to the original problem remains pending. The catalog, weighted cover,
generic propagation invariant and local-time/coherence transport also passed;
see the corresponding preserved build logs.
This bundle is not evidence of a complete JSP-000404 proof.

## Isolated Lean probes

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
