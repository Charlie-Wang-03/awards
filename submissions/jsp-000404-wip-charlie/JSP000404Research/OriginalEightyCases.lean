import JSP000404Research.OriginalFortyCases
import JSP000404Research.PlanarElevenPhaseThreshold

/-!
# Complete original lower bounds through eighty points

The coherent eleven-phase capacity supplies the second branch at n=5. Together with
the previous cases and the complete first branch it covers every cardinality from
three through eighty. The second branch for n at least six remains outside this result.
-/

namespace JSP000404Research

theorem original_lower_forty_one_through_sixty_four {N : ℕ}
    (hlo : 41 ≤ N) (hhi : N ≤ 64) : OriginalLowerBound N := by
  have hindex : 5 = Nat.clog 2 N - 1 := by interval_cases N <;> decide
  intro p hp
  obtain ⟨a, b, c, hab, hac, hbc, hangle⟩ := planar_five_sixths_angle hp (by simpa)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [Jsp404.alphaN_of_ge_four (by omega) hindex]
  norm_num
  rw [ite_eq_right (by omega : ¬N ≤ 40)]
  linarith

theorem original_lower_three_through_eighty {N : ℕ} (hlo : 3 ≤ N) (hhi : N ≤ 80) :
    OriginalLowerBound N := by
  by_cases hforty : N ≤ 40
  · exact original_lower_three_through_forty hlo hforty
  by_cases hsixtyfour : N ≤ 64
  · exact original_lower_forty_one_through_sixty_four (by omega) hsixtyfour
  have hindex : 6 = Nat.clog 2 N - 1 := by
    have hN : 65 ≤ N := by omega
    interval_cases N <;> decide
  apply original_lower_first_branch (by omega) hindex
  norm_num
  exact hhi

#print axioms original_lower_forty_one_through_sixty_four
#print axioms original_lower_three_through_eighty

end JSP000404Research
