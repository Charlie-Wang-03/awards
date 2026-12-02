# Degree-two moments and cyclic semidefinite discovery

Status: research reduction only. No new capacity theorem or original interval
has been proved here. The verified original first gap is still N=161,...,168.

## Necessary equations, with no probabilistic assumption on the geometry

Fix a finite catalog of maximal rows, and suppose a coherent family F of
exactly N catalog rows exists. Uniformly average its indicator vector over
the 60 rotations, reflections and bit complementations of C15. Put

    x_i = E[X_i],  y_ij = E[X_i X_j],  y_ii = x_i.

These are averages of actual zero-one vectors, not an extra stochastic
geometric hypothesis. They satisfy

    sum_i x_i = N,
    sum_j y_ij = N*x_i,
    0 <= y_ij <= min(x_i,x_j),
    y_ij >= x_i+x_j-1.

An incompatible pair has y_ij=0. A valid packing or core inequality
sum_(j in C) X_j <= b gives all three linear inequalities

    sum_(j in C) x_j <= b,
    sum_(j in C) y_ij <= b*x_i,
    sum_(j in C) (x_j-y_ij) <= b*(1-x_i).

The second and third follow by multiplying the original pointwise inequality
by X_i and 1-X_i, both nonnegative, before averaging. One conditional row per
symmetry orbit is sufficient only after explicitly completing the constraint
family under symmetry. The positive-weight C15 cover's word list was not
reflection-closed; it is invalid to infer that closure just from symmetry of
the row catalog. Completing it changes the three-hole base model from 7,460
to 7,550 inequalities. This correction is in the independent checker and the
current discovery script.

## An exact limitation of this linear system

At q=15,h=3,N=86, the closed system has an exact solution with denominator ten.
`verification/pair-moment-obstruction-20261202/` and its standard-library
checker preserve and verify it. Thus this particular collection of necessary
linear conditions cannot establish the conjectured bound 85.

This point is not a distribution on actual selections. For any such
distribution the moment matrix

    M = [[1, x^T], [x, Y]],  Y=(y_ij),

is positive semidefinite, since z^T M z is the expectation of a square. The
saved integer vector gives the exact negative value -4776340/10 at the
fractional point. No eigenvalue approximation is used by that checker.
Adding this one inequality excludes that point, not every possible point.
The diagnostic also found that all elementary three-variable Boolean triangle
inequalities hold at this point; that full diagnostic is not part of the
committed standard-library replay.

## Why the smaller matrix Y suffices at fixed cardinality

Assume N>0 and the displayed cardinality equations. Let 1 denote the all-ones
column. Then Y*1=N*x and 1^T*Y*1=N^2. Consequently

    M = C^T*Y*C,  C = [(1/N)*1, I].

Thus Y positive semidefinite implies M positive semidefinite; the converse
holds because Y is a principal submatrix of M. This removes the constant row
from numerical semidefinite discovery without changing this necessary condition.

## Cyclic Fourier blocks used only for discovery

Let R rotate phases, and let A=(a,R a,...,R^(l_A-1)a) be a rotation orbit of
rows. For frequency k in {0,...,14}, use this orbit only if 15 divides k*l_A.
On it put the unit vector with values exp(2*pi*i*k*s/15)/sqrt(l_A).
These vectors over all eligible orbits and frequencies form an orthonormal
basis. Since the orbit-averaged Y commutes with rotation, it is block diagonal
in that basis. Its block entry for row orbits A,B is

    B_k(A,B) = sqrt(l_A/l_B) *
      sum_(t=0,...,l_B-1) exp(2*pi*i*k*t/15)*Y(a,R^t b).

To derive it, expand the unitary contraction as a double sum in s,t, rotate
both row indices back by s, and reindex t modulo l_B. The frequency condition
makes the reindexing of the exponential well defined. The sum over s then
contributes l_A. Negative frequencies give conjugate blocks because Y is real.
Hence it is enough to check frequencies 0,...,7.

For the 550 three-hole rows there are 38 rotation orbits, and the block sizes
are 38,36,36,38,36,36,38,36. The latter seven blocks are complex Hermitian. Their
dimensions, with conjugate multiplicity two, sum to 550. The discovery script
checks this formula against direct unitary matrix multiplication and compares
the complete eigenvalue multiset on a random invariant matrix and the known
sharp 85-row family. These are numerical implementation checks, not a Lean
proof of the reduction.

Reflection further reduces these complex blocks to real blocks of the same
dimension. On a frequency space, reflection composed with complex conjugation
is an antiunitary involution T that commutes with Y. If reflection sends an
orbit representative a to R^d b, then T sends the Fourier basis vector e_A to
exp(-2*pi*i*k*d/15)*e_B. For a self-paired orbit, multiply e_A by
exp(-pi*i*k*d/15) to make it T-fixed. For a paired pair A,B, take the normalized
sum and i times the normalized difference, with this same common phase.
They form an orthonormal T-fixed basis. Matrix entries of Y in that basis are
real, because applying T conjugates their scalar values while leaving both
vectors and Y fixed. Positivity is therefore tested on real symmetric blocks
of sizes 38,36,36,38,36,36,38,36 rather than their doubled real embeddings.

The `clarabel-real` discovery backend checks this basis change coefficient by
coefficient, verifies it against direct matrix contraction and the full
spectrum, and decodes its cone vectorization back to the expected blocks on
both test matrices. It uses the isolated Clarabel 0.11.1 package. Clarabel's
[cone convention](https://clarabel.org/stable/api_cone_types/) uses upper rather
than lower triangular stacking, again scaling off-diagonal entries by sqrt(2).

The isolated numerical solver is SCS 3.3.2, installed under ignored
`artifacts/psd-python-deps`; Lean and project dependencies are unchanged.
Its [Python interface](https://www.cvxgrp.org/scs/api/python.html) and
[cone documentation](https://www.cvxgrp.org/scs/api/cones.html) specify CSC
input matrices and lower-triangle vectorization with sqrt(2) scaling of
off-diagonal entries. The complex cone interleaves their real and imaginary
parts. `artifacts/fifteen_cyclic_sdp_20261202.py` implements that encoding.

## What a successful numerical search would still require

A solver's infeasible status is not an accepted proof. A candidate certificate
must be converted to exact rational inequalities and positive-semidefinite
matrices or explicit sums of squares, with every identity independently checked.
Any geometric core it uses must have its premise checked and then formalized,
and the resulting counting certificate and actual-row bridge must pass Lean.
An approximately feasible semidefinite point is likewise not a coherent family
and cannot refute the original question.

The earlier square-cut LP search completed 18 rounds and remained numerically
feasible after 156 integer-square cuts; the last inspected minimum eigenvalue
was about -0.051. This is neither semidefinite feasibility nor infeasibility.
The Fourier-block solver is intended to resolve whether this stronger finite
relaxation is worth pursuing, rather than indefinitely repeating the same cuts.

The first SCS run stopped at 180 seconds with an inaccurate status: the maximum
linear inequality violation was about 0.0010 and the minimum full-matrix
eigenvalue about -0.00081. This is not accepted as semidefinite feasibility.
A first Clarabel run with doubled real embeddings reached its time limit
(about 196 seconds, 22 iterations): its matrix was numerically positive but
linear violation was about 3.1e-6 and dual residual about 0.013. This also is
not a mathematical conclusion. The smaller reflection-adapted real blocks
are being checked separately; time limits and solver labels do not establish
either direction of the desired capacity bound.

The reflection-adapted Clarabel run then solved the numerical feasibility
problem in about 74 seconds. Its coordinates were rationalized and the thirteen
cardinality equations corrected exactly. This yielded a fully checked rational
point for the complete linear system and a rational Gram plus strictly
diagonally dominant residual certificate for the full 550-by-550 Y. See
`verification/psd-moment-obstruction-20261202/`; the standard-library replay
passes. This establishes feasibility of the specified degree-two semidefinite
relaxation at N=86. Continuing to add only square cuts to that same linear
model cannot prove the bound 85. This is a stronger route exclusion than a
solver timeout, and still is not an actual coherent family.

The next finite formulation must retain information omitted by this model,
such as the actual shared phase chosen by each selected pair and consistency
with third rows. Alternatively, a general structural proof may bypass moment
relaxations entirely. No universal profile theorem follows from this exclusion.
