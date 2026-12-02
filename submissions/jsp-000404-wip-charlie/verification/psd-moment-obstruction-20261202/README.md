# Exact feasible semidefinite relaxation at target 86

This certificate is a rigorous limitation of the **specified** finite moment
relaxation. It is not a coherent family of 86 rows, not a planar point set,
and not a counterexample to the original problem. It does not rule out stronger
constraints, higher moments, or a different proof.

The linear conditions are those in
`../pair-moment-obstruction-20261202/README.md`: 7,550 symmetry-closed packing
and learned-core constraints, both types of row conditioning, pair bounds,
and exact-cardinality identities for N=86. Here a **different** rational point
also satisfies positive semidefiniteness. The older denominator-ten point
fails an explicit square; do not conflate the two points.

Run from the project directory:

```text
python -B scripts/check_pair_moment_obstruction.py --psd
```

The verifier uses only Python's standard library and integer/rational arithmetic.
No SCS, Clarabel, NumPy, floating eigenvalue, or Fourier reduction is trusted
by the replay. It rebuilds the catalog and symmetry action, completes the
constraint family under symmetry, and verifies every linear condition exactly.

The moment denominator is D=300000000000000. For the full 550-by-550 matrix Y,
`gram.json.gz` supplies a lower-triangular integer matrix L and scale
G=100000000000. The checker computes, entry by entry, the integer residual

    R = D*G^2 * (Y - (L/G)*(L/G)^T).

Every diagonal entry of R strictly exceeds the sum of the absolute off-diagonal
entries in that row. The least excess is

    2996681879798205000000000000000 > 0.

The common residual denominator D*G^2 is
3000000000000000000000000000000000000. Hence the residual is positive definite:
it is a sum of positive diagonal squares and, for each pair i<j, the square
with coefficient |R_ij| of e_i+sign(R_ij)*e_j. Adding the rational Gram matrix
proves Y positive definite without relying on numerical eigenvalues.

The cardinality identities give Y*1=N*x and 1^T*Y*1=N^2. Therefore the augmented
moment matrix M=[[1,x^T],[x,Y]] equals C^T*Y*C for C=[(1/N)*1,I] and is positive
semidefinite. Thus all degree-two square-nonnegativity inequalities hold at this
point. The particular linear system plus these square inequalities cannot
prove the desired bound 85, because it has this exact feasible assignment.

Discovery used Clarabel 0.11.1 on reflection-adapted real Fourier blocks, then
rounded coordinates and corrected the thirteen linear equalities exactly.
Those discovery steps are outside the trusted replay. The geometric validity
of every learned core is not re-proved here: feasibility of the explicit
relaxation is the assertion being checked. No original-problem Lean theorem
depends on this exploratory certificate.
