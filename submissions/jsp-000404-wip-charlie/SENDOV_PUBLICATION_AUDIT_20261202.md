# Published solution claim and current proof audit

Checked 2026-12-02. This note records publication status separately from proof
validity and separately from our Lean coverage.

## Original supplied PDF

The user supplied `D:/github-repos/awards/ActaMathHung_69.pdf`, the complete
378-page scanned volume 69 (1995) of Acta Mathematica Hungarica. It contains
Bl. Sendov, *Minimax of the angles in a plane configuration of points*,
printed pages 27–46, DOI https://doi.org/10.1007/BF01874605.
The article occupies PDF pages 29–48 (one-based). Printed pages 39, 40 and 42
were rendered and visually checked, rather than trusting OCR formulas.
The user PDF and rendered images are not research source files to upload.
PDF SHA-256: `785a71aa2fb338fc7a2964653d75eae4234e83bb9e881ecd1d6d1f02944ec123`.

Theorem 4.1 on printed page 42 explicitly claims the complete formula. Its
first branch is `(1 - 2/(2*n+1))*pi`, with numerator **2**, on
`2^n < N <= 2^n + 2^(n-2)`. The second branch is
`(1 - 1/(n+1))*pi`, on `2^n + 2^(n-2) < N <= 2^(n+1)`.

The lower-bound argument depends on Lemma 4.1, printed pages 37–40. On page
39 the four-centre case c.2 asserts, without deriving optimality, that a
maximizer has exponents `(n-1,n-2,n-2,n-3)`. It then gives the stronger bound
`2^n + 2^(n-3)`. Pages 39–40 proceed to a claimed induction by specifying
maximizing exponent sequences, without proving the requisite extremal step.
These intermediate assertions need independent justification and cannot be
imported as established Lean inputs. A failure of these stronger assertions
does not itself refute Lemma 4.1's weaker bound or the final formula.

## Public status, not an accepted correction

The award catalog still says **Solved**, **Lean proof: No**, and
**Eligible to claim: No**:
https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000404

An open correction issue, created 2026-11-30, reports the missing extremal
step and explicit counterexamples to the intermediate bounds:
https://github.com/TheJustinSunPrize/awards/issues/5656
At inspection it was **open**, with one comment; its proposed change to
Open/partial was not an accepted catalog correction. The author explicitly
has not inspected the Se92/Se93 short notes. Therefore this is evidence of a
specific proof problem, not grounds to assert that no complete proof can exist
anywhere in the literature.

Another public Lean research repository explicitly leaves the full general
lower bound unproved and presents counterexamples to intermediate claims:
https://github.com/yooeonwoo/erdos-504-sendov-lean
We read its public account but have not independently built that repository.
Do not report its results as our own verification or contributions.

The author's own publication list confirms the two earlier short notes:
https://parallel.bas.bg/~pencho/sendov/pap9bs.html
Se92 is volume 45(12), pages 17–20; Se93 is volume 46(5), pages 27–30.
The longer 1993 Blagoevgrad paper has a Bulgarian version in Fiz.-math. sp.
34(2), pages 118–127. This search located bibliographic records, not readable
new proofs. Earlier access attempts and the Russian-text audit are already
recorded in `UNWEIGHTED_AFFINE_THRESHOLD.md`, section 3; do not repeat them
unchanged or infer that unread sources cannot contain a repair.

## Consequence for this project

It is inaccurate to describe the problem as having no published solution
claim. It is also inaccurate to describe our remaining task as a mechanical
translation of a fully audited general proof. The project must supply a
closed general lower-bound argument, or identify and check an existing repair.
The later continuation on the same date completed the C13 finite certificates
and their original-plane transport. Imported Lean coverage is now every
N from 3 through 160, all family A, and epsilon sharpness for all N, with a
complete transitive axiom audit. This is still not a complete original proof.

## Additional formalization search

The [ATLAS source file](https://github.com/Deicyde/atlas-lean/blob/wiki/autoform-blueprint/WantedExt/Combinatorics/BlumenthalMinimaxAngleErdosProblem504Wanted.lean)
was fetched directly through the GitHub connector. Its returned blob SHA was
`fe7fb0e14583ebbf58adf71af3f4c7d5f07b9565`. The file defines the geometric
quantity and the proposed value statement, but its final declaration uses
`theorem_wanted`. Its historical solved-status comment cites Sendov; it is
not an implemented Lean proof of that statement. No source from this package
was imported, copied, or kernel-verified here.

## Further early-publication leads, not inspected proofs

The author's institutional bibliography
https://www.math.bas.bg/serdica/bibl.pdf also lists item 235:
*Plane configurations of points with minimal biggest angle*, Mathematica plus
(1993), no. 2, pp. 8--13, in Bulgarian. The publisher's indexed archive at
https://matematika-plus.eu/archive/ lists 1994 onward; the 1993 article has not
been obtained. The primary CV
https://hasumi-bg.org/CV/EN%20CV/bsendov_en/Acad_Sendov_CV_Eng_1.pdf confirms this
additional publication. It is an unread lead, not evidence of a repaired proof.

The digitization paper *Digitization of Old Mathematical Periodicals Published
by the Institute of Mathematics and Informatics, Bulgarian Academy of Sciences*
(2012), https://paws.kettering.edu/~pstanche/222-227--28-DiPP2012-Grigorova-et-al.pdf,
discusses the Physical-Mathematical Journal (1958--1993) and the institutional
repository. The earlier KT-DigiCult-Bg paper's table of 10,932 pages describes
the scale of the material to digitize; it must not be read as proof that all
those pages are now available online. The current public repository is
https://buldml.math.bas.bg/ . Its indexed periodical categories do not expose
the sought journal, and the current search did not recover the 1993 article.
The old port-8080 entry did not yield readable content through the web tool.
None of these access results establishes that the article is unavailable
elsewhere. No new early proof has been read or validated in this continuation.

Local public-site access diagnostics are kept under `artifacts/buldml-*` and
are excluded from commits. The API attempts using `content` returned the
unfiltered 8,259-record catalog, so they are **not** negative search evidence.

## Later same-day status check: MathWorld and the primary registration

The current https://mathworld.wolfram.com/MinimaxAngle.html now explicitly
describes the general interval formula as unresolved after the counterexamples
to the intermediate estimate. This is a newly observed public status statement,
not an independent proof audit by this project and not an update to the prize
catalog. It cites the primary registration
https://data.palomar-registry.org/entries/PALOMAR-2026-11-30-000038-v1.json .

The registration was fetched directly. Its status is `registered`, its review
outcome is `neutral`, and its abstract explicitly leaves the general lower
thresholds open. It fixes Yoo's source commit
`6337ae271a3150a90953e281a066e7e88f03abed`, Lean `v4.35.0-rc2`, and mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The registered theorem list comprises
the two dyadic endpoints, the upper construction, the n=3 interval case, and
counterexamples to the intermediate counting claim. It must not be described
as registration of a complete general solution. Its mechanical verification
record is external evidence; we have not rebuilt this project locally.

The pinned source files `Erdos504Sendov/DyadicLower.lean`, `Endpoint.lean`, and
`EmptySector.lean` were also read through the GitHub connector. The endpoint
argument uses sector-code injectivity, a ghost code at an absent direction,
and the fewer-than-2n supporting vertices to exclude cardinality `2^n-1`
under a strict cap. It does not supply the missing `5*2^(n-2)+1` threshold.
No code or new dependency from that repository has been imported here.

A further primary-source check read Peter J. Dukes, *The deviation from right
angles in k-subsets of points in the plane*, arXiv:2605.01281v1,
https://arxiv.org/html/2605.01281v1 . Section 3 uses angular-bin chain labels
for an asymptotic logarithmic bound and a Szekeres construction for the other
direction. It discusses Sendov's intermediate-cardinality work but supplies
no proof of the missing exact family-B threshold. This related 2026 paper is
therefore not a replacement complete solution.
