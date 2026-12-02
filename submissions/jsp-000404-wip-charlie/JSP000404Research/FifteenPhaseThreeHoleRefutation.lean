import JSP000404Research.CheckedLRAT

/-!
# Propositional refutation for the three-hole C15 certificate

This theorem concerns only the retained CNF. Its geometric and conditional-dual
interpretation must be proved separately before deriving any capacity bound.
-/

namespace JSP000404Research.FifteenPhaseSAT

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
checked_lrat_files three_hole_refutation
  "artifacts/pair-phase-capacity-reduced-20261202.cnf"
  "artifacts/pair-phase-capacity-reduced-20261202.lrat"

#print axioms three_hole_refutation

end JSP000404Research.FifteenPhaseSAT
