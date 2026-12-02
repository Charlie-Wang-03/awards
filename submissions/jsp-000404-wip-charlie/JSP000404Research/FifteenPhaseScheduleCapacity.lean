import JSP000404Research.FifteenPhaseRows
import JSP000404Research.FifteenPhaseCapacity

/-! Transport the weighted row bound through every original shared event. -/

namespace JSP000404Research.FifteenPhase

theorem card_le_168_of_ordered_times {V : Type*} [LinearOrder V] [Fintype V]
    (time : V → V → ℤ) (hsymm : ∀ v w, time v w = time w v)
    (hspan : ∀ v e f, v ≠ e → v ≠ f → |time v f - time v e| ≤ 15)
    (hsame : ∀ v e f, v ≠ e → v ≠ f → decide (v < e) = decide (v < f) →
      |time v f - time v e| ≤ 13)
    (hdifferent : ∀ v e f, v ≠ e → v ≠ f → decide (v < e) ≠ decide (v < f) →
      2 ≤ |time v f - time v e|) : Fintype.card V ≤ 168 := by
  obtain ⟨r, hvalid, hevent⟩ := exists_rows_of_local_times time (fun v e ↦ v ≠ e)
    (fun v e ↦ decide (v < e)) hspan hsame hdifferent
  apply card_le_168_of_rows r hvalid
  intro v w hvw
  have hsign : decide (v < w) ≠ decide (w < v) := by
    rcases lt_or_gt_of_ne hvw with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le]
  refine ⟨phaseOf (time v w), OddWire.eventBit (time v w) (decide (v < w)),
    OddWire.eventBit (time v w) (decide (w < v)), hevent v w hvw, ?_,
    OddWire.eventBit_ne hsign⟩
  simpa only [hsymm w v] using hevent w v hvw.symm

#print axioms card_le_168_of_ordered_times

end JSP000404Research.FifteenPhase
