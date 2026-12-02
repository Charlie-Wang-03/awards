# Critical cycles need not share an event

Run `python -B scripts/check_critical_cycle_separation.py`.

The source is the already preserved **actual twenty-point planar configuration**
in `verification/affine-partition-20261105/cover.json`. The checker independently
verifies distinctness and absence of collinear triples, orders its pair directions
by exact rational slopes, and reconstructs the consecutive-event wire graph.

The certificate gives an integer feasible potential at doubled period 9 and two
vertex-disjoint directed simple cycles with lengths 9 and 37. Each cycle has
total wrap 2 and unit-delay sum 9, and every one of its arcs is tight. Summing
the delay inequalities gives period at least 9/2; the feasible potential gives
the reverse inequality. Thus both cycles are critical at the exact optimum.

This excludes both a universal common crossing event and pairwise intersection
of all odd-optimum critical cycles, even for an actual planar order. It does
**not** exclude a unique cyclic strongly connected component: the exploratory
tight-graph audit places these two cycles in the same component. It also does
not refute the original minimax-angle formula. The data concern the optimal
retiming of the point order, not the actual angular maximum of these coordinates.

This is independently checked finite research evidence outside the Lean chain.
No new axiom, assumption, or theorem dependency is introduced.
