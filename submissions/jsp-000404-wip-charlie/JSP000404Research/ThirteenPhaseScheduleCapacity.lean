import JSP000404Research.ThirteenPhaseSchedule
import JSP000404Research.ThirteenPhaseCapacity

/-! Apply the coherent-row capacity to the actual ordered integer event times. -/

namespace JSP000404Research.ThirteenPhase

theorem card_le_eighty_of_ordered_times {V : Type*} [LinearOrder V] [Fintype V]
    (time : V → V → ℤ) (hsymm : ∀ v w, time v w = time w v)
    (hspan : ∀ v e f, v ≠ e → v ≠ f → |time v f - time v e| ≤ 13)
    (hsame : ∀ v e f, v ≠ e → v ≠ f → decide (v < e) = decide (v < f) →
      |time v f - time v e| ≤ 11)
    (hdifferent : ∀ v e f, v ≠ e → v ≠ f → decide (v < e) ≠ decide (v < f) →
      2 ≤ |time v f - time v e|)
    (hbetween : ∀ {a b c}, a < b → b < c → Between (time a c) (time a b) (time b c)) :
    Fintype.card V ≤ 80 := by
  obtain ⟨r, hvalid, hshared, hcoherent⟩ :=
    exists_coherent_rows_of_ordered_times time hsymm hspan hsame hdifferent hbetween
  exact card_le_eighty_of_coherent_rows r hvalid (fun v w ↦ phaseOf (time v w)) hshared hcoherent

#print axioms card_le_eighty_of_ordered_times

end JSP000404Research.ThirteenPhase
