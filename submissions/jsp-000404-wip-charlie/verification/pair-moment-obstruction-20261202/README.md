# Exact obstruction to a specified degree-two relaxation

This is **not** a family of 86 coherent rows, a planar point configuration, or
a counterexample to JSP-000404. It shows why one finite collection of necessary
linear inequalities does not prove the three-hole C15 bound 85.

For hypothetical selection indicators X_i, introduce moments
x_i=E[X_i] and y_ij=E[X_i X_j]. The expectation averages rotations, reflection,
and complementation. A family of exactly N=86 would satisfy

* sum_i x_i=N and sum_(j!=i) y_ij=(N-1)x_i;
* 0<=y_ij<=min(x_i,x_j), y_ij>=x_i+x_j-1;
* y_ij=0 when two rows have no opposite occupied phase;
* each listed packing/core inequality, and its versions multiplied by X_i
  and by 1-X_i, using X_i^2=X_i.

The original base model contains 7,460 inequalities: incompatible pairs, 1,690 learned
geometric cores (the fixed list in `moments.json`), and compatible-word packing
constraints from the retained C15 cover. Its cover-word list was not fully
reflection-closed. The verifier explicitly adds the missing symmetry images,
giving 7,550 base constraints, and verifies the stronger closed system. This
correction is required before using one conditional row per symmetry orbit.
It does not re-prove geometric validity of the learned
cores, and the certificate does not assert feasibility for every possible
higher-order geometric constraint.

`moments.json` specifies an exact feasible solution with denominator ten,
using nonzero orbit representatives. Unlisted moments are zero. The independent
standard-library checker reconstructs the catalog and symmetry action, checks
closure of the entire constraint family under generators, then verifies all
equations, inequalities and both types of conditional inequalities. Checking
one row per orbit is justified by the explicitly checked closure.

However, any actual selection distribution also satisfies

    E[(z_0 + sum_i z_i X_i)^2] >= 0

for every integer vector z. `negative-square.json` gives an integer vector
for which the purported moments yield -4776340/10. The verifier evaluates this
quadratic expression using integer arithmetic; it does not trust the numerical
eigenvalue that suggested the vector. Thus this particular fractional point
cannot arise from actual selections, even though it passes the stated linear
relaxation. Excluding this point alone does not exclude all feasible points.

Run from the project directory:

```text
python -B scripts/check_pair_moment_obstruction.py
```

The accompanying exploratory square-cut LP search has not produced an exact
infeasibility certificate or a Lean capacity theorem. The original first gap
remains N=161; no new theorem is imported into the original-problem chain.
