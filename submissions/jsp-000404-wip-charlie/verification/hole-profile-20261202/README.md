# Finite three-hole profile certificates

Status: independent standard-library verification passed; these new profile
refinements are not yet formalized in Lean. They do not extend the accepted
original cardinality ranges and do not prove the general binomial conjecture.

The finite statements exclude 12 maximal three-hole rows on C9 and 27 on C11,
provided all pairwise opposite phases can be chosen simultaneously with
triangle coherence. For each triangle the parity-untwisted directions must
give a total order, and its outer-pair phase must lie between the other two.
The conclusions are the componentwise bounds 11 and 26 respectively.

The certificates use exact support weights. Each chosen row has weight 2
(C9) or 4 (C11); the available word weights total 24 or 110. Opposite rows
have disjoint compatible words. A counterexample would therefore leave at
most zero or two units of missing word weight. Assigning missing-word flags
and their prefix counters would satisfy the preserved CNF. Every remaining
clause forbids an independently verified incoherent subset of rows. The RUP
proof derives the empty clause, contradicting that assignment.

The checker verifies the catalogs with a different three-symbol recursion,
checks shared-phase triangle relations by explicitly enumerating vertex
orders, propagates domains for every geometric clause, verifies exact cover
weights and the complete arithmetic clause template, and replays each RUP
step. It does not trust the discovery LP, Z3, CaDiCaL, or their status strings.

From the Lean project directory, run for each q=9 and q=11:

```text
python -B scripts/check_hole_profile_certificate.py --period 9 --length 6 --target 12 --cover verification/hole-profile-20261202/q9-cover.json --cnf verification/hole-profile-20261202/q9-h3.cnf.gz --lrat verification/hole-profile-20261202/q9-h3.lrat.gz --output artifacts/q9-hole-profile-check.json
python -B scripts/check_hole_profile_certificate.py --period 11 --length 8 --target 27 --cover verification/hole-profile-20261202/q11-cover.json --cnf verification/hole-profile-20261202/q11-h3.cnf.gz --lrat verification/hole-profile-20261202/q11-h3.lrat.gz --output artifacts/q11-hole-profile-check.json
```

The preserved check reports give all compressed-file SHA-256 hashes. C9 has
126 variables, 480 clauses and 144 RUP additions. C11 has 616 variables,
2,240 clauses and 4,324 RUP additions. These files are generated research
evidence, not third-party source code or the user-supplied journal PDF.
