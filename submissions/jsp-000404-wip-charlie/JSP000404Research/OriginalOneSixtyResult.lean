import JSP000404Research.OriginalOneSixtyCases
import JSP000404Research.OriginalUpperBound

/-!
# The original extremal formula for three through one hundred sixty points

The finite-range lower theorem and the attributed all-cardinality ordinary
construction give both quantifier directions and equality with the genuine
geometric extremum. This module makes no claim for every cardinality.
-/

namespace JSP000404Research

theorem original_problem_three_through_one_sixty {N : ℕ} (hlo : 3 ≤ N) (hhi : N ≤ 160) :
    OriginalLowerBound N ∧ OriginalSharpness N :=
  ⟨original_lower_three_through_one_sixty hlo hhi, original_sharpness_allN N hlo⟩

theorem geometric_alpha_eq_three_through_one_sixty {N : ℕ} (hlo : 3 ≤ N) (hhi : N ≤ 160) :
    JSP404.alpha N = Jsp404.alphaN N := by
  apply le_antisymm (Jsp404.alpha_le_alphaN N hlo)
  exact JSP404.le_alpha ((originalLowerBound_iff_guaranteed N).1
    (original_lower_three_through_one_sixty hlo hhi))

#print axioms original_problem_three_through_one_sixty
#print axioms geometric_alpha_eq_three_through_one_sixty

end JSP000404Research
