import JSP000404Research.CheckedLRAT

/-! Importable kernel reconstruction of the retained ten/twelve-row CNF refutation.

The kernel checks every RUP step. The connection to coherent rows is separate.
-/

namespace JSP000404Research.ThirteenPhaseSAT

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
checked_lrat_files other_refutation
  "artifacts/thirteen-ten-twelve-reduced-20261202.cnf"
  "artifacts/thirteen-ten-twelve-reduced-20261202.lrat"

#print axioms other_refutation

end JSP000404Research.ThirteenPhaseSAT
