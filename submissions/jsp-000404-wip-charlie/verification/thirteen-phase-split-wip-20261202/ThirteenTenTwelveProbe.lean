import JSP000404Research.CheckedLRAT

/-! Isolated kernel check of the C13 length-ten/twelve propositional certificate.
This is not yet connected to row families or planar configurations. -/

namespace JSP000404Research.ThirteenPhaseProbe

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
checked_lrat_files ten_twelve_refutation
  "artifacts/thirteen-ten-twelve-reduced-20261202.cnf"
  "artifacts/thirteen-ten-twelve-reduced-20261202.lrat"

#print axioms ten_twelve_refutation

end JSP000404Research.ThirteenPhaseProbe
