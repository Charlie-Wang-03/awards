# Finite witnesses for sparse five-phase graph colouring

These are research certificates, not a new Lean capacity proof. The universal
choice of a suitable five-phase core remains open. The written implication from
such a core to the family-B capacity is in `SPARSE_PHASE_COLOURING_RESEARCH.md`.

`positive-witnesses.json` stores one proper five-colouring and complementary
binary encoding for each of three already committed coherent clocks: the
nine-wire fixed-MIS obstruction, eighteen-wire five-window obstruction, and
nineteen-wire uniform-height obstruction. The input clocks are referenced by
project-relative path; no external research input or user-provided PDF is copied.

`unique-core-39.json` additionally gives a coherent thirty-nine-wire q=11 clock
with a unique five-colourable odd-gap core `(1,2,3,4,5)`. The other 76 cores each
have a supplied six-clique. The checker enumerates the complete set of 77 cores
and verifies all these short negative certificates, without trusting a failed
colouring search. This excludes promising multiple good cores in every clock,
but leaves existence of at least one good core open. Euclidean realizability
of this abstract clock is not asserted.

The bundle also gives an induced five-cycle in a sparse core graph of the
eighteen-wire clock. This excludes a blanket assumption that these graphs are
perfect. It does not exhibit a graph of clique number five and chromatic number
six, or refute five-colourable core selection.

Replay from the research project directory, using only the Python standard library:

```powershell
python -B scripts/check_sparse_phase_colouring.py
```

This checker does not import the discovery or colouring search. It directly
checks the input triangle inequalities, core and complementary-pair partition,
all graph colouring edges, all prescribed endpoint choices, and injectivity
of the combined finite code. It separately checks the exact induced-cycle edges.
The exhaustive search program is `scripts/sparse_phase_colouring.py`; node-limit
results are explicitly UNKNOWN, not failures or certificates of non-colourability.
