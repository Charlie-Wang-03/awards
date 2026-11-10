# Collapse locality and a fixed-phase obstruction

The exact eight-wire witness has doubled period nine. At phase zero its
bad-triple hypergraph is uncolourable and has no complete bad five-set.
Other phases admit colourings. It is not a counterexample to the original
problem or to the phase-existential collapse conjecture.

Run `python -B scripts/check_collapse_locality.py` from the project root.
Only Python's standard library is required. `exact-check.json` contains the
verified adjacent reversal, bad triples, colouring counts and one successful
assignment per feasible phase. Full source values are in
`nonclique-witness.json`. Mathematical definitions, proofs of the locality
lemmas, and limitations are in `../../UNIT_COLLAPSE_LOCALITY_RESEARCH.md`.
