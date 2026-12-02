# A positive-deficiency plateau for core exchange

This is a finite research countercertificate, outside the Lean proof chain.
It refutes a proposed local strategy for selecting a capacity-five core, not
the original geometric conjecture or the existence of a suitable core.

The input is the previously preserved coherent 39-wire clock of doubled period
11 in `verification/sparse-phase-colouring-20261202/unique-core-39.json`.
Its SHA256 after CRLF-to-LF normalization is pinned in `certificate.json`;
this tolerates Git's Windows checkout line endings without changing the data.
No new realization claim is made.

For each of its 77 odd-gap five-cores C, let d(C) be 39 minus the maximum
number of wires assignable to compatible complementary binary words, with
capacity five per word. The certificate proves each optimum in both directions:

* A partial assignment assigns exactly 39-d(C) distinct wires, respects their
  allowed words, and uses each word at most five times.
* A wire set S has allowed-word union U with |S|-5|U|=d(C), so no assignment
  can cover more than 39-d(C) wires.

Declare two cores adjacent if one coordinate is replaced, and the resulting
core still has five odd cyclic gaps. The replaced coordinate may move any
distance. This includes, but is stronger than, the usual local move by two.

There is a connected set P of 15 cores with d(C)=3. It contains, for example,
`(0,1,2,5,6)`. All 37 cores adjacent to P but outside it have deficiency at
least four. Nevertheless, ten cores elsewhere have deficiency zero. The
minimum number of coordinates changed between a member of P and a zero-deficit
core is two.

Thus no path that changes only one core coordinate at a time and never
increases deficiency can reach a feasible core from P. Equal-deficiency moves
do not fix the obstruction. This excludes both strict descent and descent
with plateau exploration as universal selection proofs. It leaves arbitrary
global selection, larger simultaneous exchanges, and prior retiming open.

Run the independent, standard-library checker from the project directory:

```powershell
python -B scripts/check_capacity_core_plateau.py
```

The checker reconstructs every allowed word, verifies all clock triangle
constraints, all 77 primal/dual optimum certificates, the plateau's
connectivity, its complete boundary, and the ten feasible cores. It does not
import a matching solver or the discovery program. These are exact finite
checks, not Lean kernel theorems.

The exploratory generator and six-clock audit are retained locally as
`artifacts/audit_capacity_exchange_20261202.py` and
`artifacts/capacity-core-landscape-20261202.json`.
