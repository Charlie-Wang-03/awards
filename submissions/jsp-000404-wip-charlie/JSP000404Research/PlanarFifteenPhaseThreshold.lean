import JSP000404Research.OrderedFifteenPhase
import JSP000404Research.PlanarFirstThreshold

/-!
# Seven-eighths-pi angles in sets of at least 169 points

This is a partial improvement in family B(7), whose desired cardinality bound
is 160. It is not the complete second branch or the unrestricted original problem.
-/

namespace JSP000404Research

theorem planar_card_le_168_of_width {V : Type*} [Fintype V]
    {p : V → Plane} (hp : Function.Injective p) {lam width : ℝ}
    (hcap : AngleCap p lam) (hwidth : 0 < width) (hlam : lam = Real.pi / width)
    (hbound : width < 8) : Fintype.card V ≤ 168 := by
  classical
  by_cases hsmall : Fintype.card V ≤ 2
  · omega
  have hlarge : 3 ≤ Fintype.card V := by omega
  let m := Fintype.card V - 2
  have hm : 0 < m := by dsimp [m]; omega
  have hcard : Fintype.card V = m + 2 := by dsimp [m]; omega
  let := ProjectionOrdered.projectionLinearOrder hp
  let D := ProjectionOrdered.genericDirectionData_sendov hp hcap hwidth hlam
  have hinjective : ∀ v, Function.Injective (D.localDirectionValue v) :=
    ProjectionOrdered.generic_localDirectionValue_injective hp hcap hwidth hlam
  have hcardProjection : Fintype.card (ProjectionOrdered V) = Fintype.card V :=
    Fintype.card_congr (show ProjectionOrdered V ≃ V from Equiv.refl V)
  have hlampos : 0 < lam := by rw [hlam]; exact div_pos Real.pi_pos hwidth
  have hscale : lam * width = Real.pi := by rw [hlam]; exact div_mul_cancel₀ _ hwidth.ne'
  have hcycles := OrderedWires.simple_cycle_winding_of_forward_lift D hinjective
    (hcardProjection.trans hcard) (ProjectionOrdered.genericForwardAngleLift hp)
    hwidth hlampos hscale (fun _ _ ↦ rfl)
  have h := OrderedWires.card_le_168_of_winding D hinjective
    (hcardProjection.trans hcard) hm hwidth hbound hcycles
  simpa only [hcardProjection] using h

/-- The weaker bound 168 applies to every ordinary finite planar configuration. -/
theorem planar_card_le_168_of_strict_angles {V : Type*} [Fintype V]
    {p : V → Plane} (hp : Function.Injective p)
    (hcap : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      EuclideanGeometry.angle (p a) (p b) (p c) < 7 * Real.pi / 8) :
    Fintype.card V ≤ 168 := by
  obtain ⟨lam, hstronger, hnewcap⟩ := exists_stronger_angleCap p (by positivity) hcap
  have hlampos : 0 < lam := by nlinarith [Real.pi_pos]
  have hwidth : 0 < Real.pi / lam := div_pos Real.pi_pos hlampos
  have hbound : Real.pi / lam < 8 := (div_lt_iff₀ hlampos).mpr (by linarith)
  exact planar_card_le_168_of_width hp hnewcap hwidth
    (by rw [div_div_cancel₀ Real.pi_ne_zero]) hbound

theorem planar_seven_eighths_angle {V : Type*} [Fintype V]
    {p : V → Plane} (hp : Function.Injective p) (hcard : 168 < Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      7 * Real.pi / 8 ≤ EuclideanGeometry.angle (p a) (p b) (p c) := by
  by_contra! h
  have hcap := planar_card_le_168_of_strict_angles hp h
  omega

#print axioms planar_card_le_168_of_strict_angles
#print axioms planar_seven_eighths_angle

end JSP000404Research
