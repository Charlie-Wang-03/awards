import JSP000404Research.CheckedLRAT

/-! Isolated propositional certificate, not a planar cardinality theorem. -/

namespace JSP000404Research.ThirteenPhaseProbe

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
checked_lrat_files eight_refutation
  "artifacts/thirteen-eight-reduced-20261202.cnf"
  "artifacts/thirteen-eight-reduced-20261202.lrat"

#print axioms eight_refutation

end JSP000404Research.ThirteenPhaseProbe
