import JSP000404Research.OriginalEightyCases
import JSP000404Research.PlanarThirteenPhaseThreshold

/-!
# Original lower bounds through one hundred sixty points

This module depends on the complete C13 certificate chain. It is not a statement
for arbitrary cardinality: the second branch at n at least seven remains separate.
-/

namespace JSP000404Research

theorem original_lower_eighty_one_through_one_twenty_eight {N : ℕ}
    (hlo : 81 ≤ N) (hhi : N ≤ 128) : OriginalLowerBound N := by
  have hindex : 6 = Nat.clog 2 N - 1 := by interval_cases N <;> decide
  intro p hp
  obtain ⟨a, b, c, hab, hac, hbc, hangle⟩ := planar_six_sevenths_angle hp (by simpa)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [Jsp404.alphaN_of_ge_four (by omega) hindex]
  norm_num
  rw [ite_eq_right (by omega : ¬N ≤ 80)]
  linarith

theorem original_lower_three_through_one_sixty {N : ℕ} (hlo : 3 ≤ N) (hhi : N ≤ 160) :
    OriginalLowerBound N := by
  by_cases heighty : N ≤ 80
  · exact original_lower_three_through_eighty hlo heighty
  by_cases honetwentyeight : N ≤ 128
  · exact original_lower_eighty_one_through_one_twenty_eight (by omega) honetwentyeight
  have hindex : 7 = Nat.clog 2 N - 1 := by
    have hN : 129 ≤ N := by omega
    interval_cases N <;> decide
  apply original_lower_first_branch (by omega) hindex
  norm_num
  exact hhi

#print axioms original_lower_eighty_one_through_one_twenty_eight
#print axioms original_lower_three_through_one_sixty

end JSP000404Research
