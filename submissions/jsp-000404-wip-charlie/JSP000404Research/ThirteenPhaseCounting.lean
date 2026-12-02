import JSP000404Research.ThirteenPhaseCover

/-! The exact missing-weight budgets used by the two C13 refutation certificates. -/

namespace JSP000404Research.ThirteenPhase

open scoped BigOperators

theorem eight_missing_weight_bound {selected : Finset (Fin 520)}
    (hselected : selected ⊆ eightRows)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support)
    (hsize : 18 ≤ selected.card) :
    (∑ s ∈ eightSlots \ selected.biUnion support, slotWeight s) ≤ 6 := by
  have hgroup (i) (hi : i ∈ selected) : support i ⊆ eightSlots := by
    simpa [hselected hi] using support_group i
  have h := missing_group_weight hgroup hdisjoint
  rw [group_weights.1] at h
  omega

theorem other_missing_weight_bound {selected : Finset (Fin 520)}
    (hselected : ∀ i ∈ selected, i ∉ eightRows)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support)
    (hsize : 64 ≤ selected.card) :
    (∑ s ∈ otherSlots \ selected.biUnion support, slotWeight s) ≤ 4 := by
  have hgroup (i) (hi : i ∈ selected) : support i ⊆ otherSlots := by
    simpa [hselected i hi] using support_group i
  have h := missing_group_weight hgroup hdisjoint
  rw [group_weights.2] at h
  omega

theorem card_le_eighty_of_group_bounds (selected : Finset (Fin 520))
    (height : (selected ∩ eightRows).card ≤ 17)
    (hother : (selected \ eightRows).card ≤ 63) : selected.card ≤ 80 := by
  have h := Finset.card_inter_add_card_sdiff selected eightRows
  omega

#print axioms eight_missing_weight_bound
#print axioms other_missing_weight_bound

end JSP000404Research.ThirteenPhase
