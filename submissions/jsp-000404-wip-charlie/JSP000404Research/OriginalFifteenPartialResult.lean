import JSP000404Research.PlanarFifteenPhaseThreshold
import JSP000404Research.OriginalUpperBound

/-!
# The original extremal formula for 169 through 256 points

This partial interval does not fill the remaining gap at 161 through 168.
The lower bound uses the capacity-168 cover; sharpness is the attributed
all-cardinality construction already imported by OriginalUpperBound.
-/

namespace JSP000404Research

theorem original_lower_169_through_256 {N : ℕ} (hlo : 169 ≤ N) (hhi : N ≤ 256) :
    OriginalLowerBound N := by
  have hindex : 7 = Nat.clog 2 N - 1 := by interval_cases N <;> decide
  intro p hp
  obtain ⟨a, b, c, hab, hac, hbc, hangle⟩ :=
    planar_seven_eighths_angle hp (by simp only [Fintype.card_fin]; omega)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [Jsp404.alphaN_of_ge_four (by omega) hindex]
  norm_num
  rw [ite_eq_right (by omega : ¬N ≤ 160)]
  linarith

theorem original_problem_169_through_256 {N : ℕ} (hlo : 169 ≤ N) (hhi : N ≤ 256) :
    OriginalLowerBound N ∧ OriginalSharpness N :=
  ⟨original_lower_169_through_256 hlo hhi, original_sharpness_allN N (by omega)⟩

theorem geometric_alpha_eq_169_through_256 {N : ℕ} (hlo : 169 ≤ N) (hhi : N ≤ 256) :
    JSP404.alpha N = Jsp404.alphaN N := by
  apply le_antisymm (Jsp404.alpha_le_alphaN N (by omega))
  exact JSP404.le_alpha ((originalLowerBound_iff_guaranteed N).1
    (original_lower_169_through_256 hlo hhi))

#print axioms original_problem_169_through_256
#print axioms geometric_alpha_eq_169_through_256

end JSP000404Research
