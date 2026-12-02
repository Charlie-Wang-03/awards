import JSP000404Research.ThirteenPhaseCNFModel
import JSP000404Research.ThirteenPhaseCounterBounds

/-! Combine the exact refutations with coherent rows and their actual cover budgets. -/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 4096

theorem eight_selected_card_le_seventeen {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (selected : Finset (Fin 520)) (hactive : selected ⊆ eightRows)
    (hvertices : ∀ r ∈ selected, ∃ v, codes v = r)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support) : selected.card ≤ 17 := by
  classical
  by_contra hlarge
  have hsize : 18 ≤ selected.card := by omega
  have hbound := eight_missing_weight_bound hactive hdisjoint hsize
  rw [← eight_prefix_weight] at hbound
  have hmodel := references_satisfied (by decide : 0 < 52) (by decide : 0 < 78)
    codes phase hshared hcoherent Projected.certificateBatches Projected.certificateBatches_valid
    selected eightRows hactive hvertices eightCounterSlots eightCounterInput 6 hbound
    eightInitialReferences
  change Sat.Valuation.satisfies_fmla _ (eightInitialReferences.map eightInterpret) at hmodel
  rw [eightInitialReferences_map, eightModelFormula_eq] at hmodel
  exact ThirteenPhaseSAT.eight_refutation _ hmodel

theorem other_selected_card_le_sixty_three {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (selected : Finset (Fin 520)) (hactive : selected ⊆ Finset.univ \ eightRows)
    (hvertices : ∀ r ∈ selected, ∃ v, codes v = r)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support) : selected.card ≤ 63 := by
  classical
  by_contra hlarge
  have hsize : 64 ≤ selected.card := by omega
  have hbound := other_missing_weight_bound
    (fun i hi ↦ (Finset.mem_sdiff.mp (hactive hi)).2) hdisjoint hsize
  rw [← other_prefix_weight] at hbound
  have hmodel := references_satisfied (by decide : 0 < 130) (by decide : 0 < 260)
    codes phase hshared hcoherent Projected.certificateBatches Projected.certificateBatches_valid
    selected (Finset.univ \ eightRows) hactive hvertices otherCounterSlots otherCounterInput 4 hbound
    otherInitialReferences
  change Sat.Valuation.satisfies_fmla _ (otherInitialReferences.map otherInterpret) at hmodel
  rw [otherInitialReferences_map, otherModelFormula_eq] at hmodel
  exact ThirteenPhaseSAT.other_refutation _ hmodel

theorem selected_card_le_eighty {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (selected : Finset (Fin 520)) (hvertices : ∀ r ∈ selected, ∃ v, codes v = r)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support) : selected.card ≤ 80 := by
  apply card_le_eighty_of_group_bounds
  · apply eight_selected_card_le_seventeen codes phase hshared hcoherent
      (selected ∩ eightRows) Finset.inter_subset_right
      (fun r hr ↦ hvertices r (Finset.mem_inter.mp hr).1)
    intro i hi j hj hij
    exact hdisjoint (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1 hij
  · apply other_selected_card_le_sixty_three codes phase hshared hcoherent
      (selected \ eightRows)
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
    · intro r hr
      exact hvertices r (Finset.mem_sdiff.mp hr).1
    · intro i hi j hj hij
      exact hdisjoint (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 hij

#print axioms selected_card_le_eighty

end JSP000404Research.ThirteenPhase
