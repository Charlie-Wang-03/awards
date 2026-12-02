# Sparse-core capacity allocation: exact finite evidence

This bundle is research evidence, outside the Lean proof chain. It does not
prove a universal core-selection theorem or any new original cardinality.

Run the independent, standard-library checker:

```powershell
python -B scripts/check_sparse_capacity_allocation.py
```

The checker imports no discovery code or solver. It checks every original
ordered-triangle condition, recomputes signed rows and all compatible binary
words on the complementary adjacent pairs, and verifies the certificates.

1. The preserved thirty-nine-wire clock has a capacity-five assignment at core
   `(0,1,2,3,4)`, although that core's crossing graph contains the six-clique
   `(7,8,15,17,31,34)`. Thus capacity allocation is strictly weaker than proper
   five-colouring of the whole core graph. The source clock is referenced from
   the earlier committed sparse-phase-colouring bundle; it is not duplicated.
2. An eighteen-wire period-nine clock at core `(1,2,3,6,7)` defeats checking
   only cube faces for Hall expansion. Sixteen wires have allowed words whose
   union is exactly `{1,2,3}`, so capacity five is impossible. Yet every one of
   the nine faces of the two-dimensional binary cube satisfies its capacity
   inequality. For the singleton cells 0,1,2,3 the forced counts are 2,5,5,4;
   for edges `{0,1}`, `{0,2}`, `{1,3}`, `{2,3}` they are 7,7,10,10; the full
   cube contains all 18 wires. Non-face word subsets therefore cannot be
   omitted from the Hall condition. Other cores of this clock do allow
   allocation; this is not a counterexample to the original problem.

The discovery experiment `artifacts/search_nonface_hall_20261202.py` used seed
20261207 and exact insertion-DP sampling. It found the second witness after
1,895 distinct clocks and 2,123 exchange attempts in 7.64 seconds. A preceding
SMT attempt at three other fixed cores timed out in every case; no UNSAT or
universality claim is based on it. The clock's Euclidean realizability has
not been established. Both results concern the coherent-clock route only.
