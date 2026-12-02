import JSP000404Research.ThirteenPhaseCounterData
import JSP000404Research.ThirteenPhaseCNFSemantics

/-! Derive the precise SAT counter budgets from disjoint actual cover supports. -/

namespace JSP000404Research.ThirteenPhase

open scoped BigOperators

theorem eight_prefix_weight (selected : Finset (Fin 520)) :
    ElevenPhase.prefixCount
      (WeightedMissing.inputBit (by decide : 0 < 78) eightCounterInput
        (missingSlotBit eightCounterSlots selected)) 78 =
      ∑ s ∈ eightSlots \ selected.biUnion support, slotWeight s := by
  exact WeightedMissing.prefix_eq_missing_weight (by decide) eightCounterSlots eightCounterInput
    eightSlots (selected.biUnion support) slotWeight eight_counter_group eight_counter_fibers

theorem other_prefix_weight (selected : Finset (Fin 520)) :
    ElevenPhase.prefixCount
      (WeightedMissing.inputBit (by decide : 0 < 260) otherCounterInput
        (missingSlotBit otherCounterSlots selected)) 260 =
      ∑ s ∈ otherSlots \ selected.biUnion support, slotWeight s := by
  exact WeightedMissing.prefix_eq_missing_weight (by decide) otherCounterSlots otherCounterInput
    otherSlots (selected.biUnion support) slotWeight other_counter_group other_counter_fibers

theorem eight_counter_satisfied {selected : Finset (Fin 520)}
    (hselected : selected ⊆ eightRows)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support)
    (hsize : 18 ≤ selected.card) :
    (WeightedMissing.valuation (by decide : 0 < 52) (by decide : 0 < 78) eightCounterInput
      (missingSlotBit eightCounterSlots selected) (fun r ↦ r ∈ selected) 6).satisfies_fmla
      (ElevenPhase.sequentialClauses
        (fun i ↦ 520 + (eightCounterInput ⟨i % 78, Nat.mod_lt _ (by decide)⟩).val) 572 78 6) := by
  apply WeightedMissing.counter_satisfied
  rw [eight_prefix_weight]
  exact eight_missing_weight_bound hselected hdisjoint hsize

theorem other_counter_satisfied {selected : Finset (Fin 520)}
    (hselected : ∀ i ∈ selected, i ∉ eightRows)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support)
    (hsize : 64 ≤ selected.card) :
    (WeightedMissing.valuation (by decide : 0 < 130) (by decide : 0 < 260) otherCounterInput
      (missingSlotBit otherCounterSlots selected) (fun r ↦ r ∈ selected) 4).satisfies_fmla
      (ElevenPhase.sequentialClauses
        (fun i ↦ 520 + (otherCounterInput ⟨i % 260, Nat.mod_lt _ (by decide)⟩).val) 650 260 4) := by
  apply WeightedMissing.counter_satisfied
  rw [other_prefix_weight]
  exact other_missing_weight_bound hselected hdisjoint hsize

#print axioms eight_counter_satisfied
#print axioms other_counter_satisfied

end JSP000404Research.ThirteenPhase
