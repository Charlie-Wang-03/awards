import JSP000404Research.CheckedLRAT

/-! Importable kernel reconstruction of the retained eight-row CNF refutation.

Restore and hash-check the inputs with `scripts/restore_thirteen_phase_split.py`,
then reproduce the retained subset with `scripts/reduce_initial_lrat.py`.
This propositional theorem alone makes no claim about a geometric configuration.
-/

namespace JSP000404Research.ThirteenPhaseSAT

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
checked_lrat_files eight_refutation
  "artifacts/thirteen-eight-reduced-20261202.cnf"
  "artifacts/thirteen-eight-reduced-20261202.lrat"

#print axioms eight_refutation

end JSP000404Research.ThirteenPhaseSAT
