import JSP000404Research.FifteenPhaseSupportData

/-! A weighted cover gives the finite bound 168, short of the desired 160. -/

namespace JSP000404Research.FifteenPhase.Sparse

open scoped BigOperators

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def support (i : Fin 1366) : Finset (Fin 690) :=
  (supportSlots i).toFinset

def slots (g : ℕ) : Finset (Fin 690) :=
  Finset.univ.filter fun slot ↦ slotGroup slot = g

theorem row_group_bound : ∀ i : Fin 1366, rowGroup i < 4 := by
  decide +kernel

theorem support_weight : ∀ i : Fin 1366, (∑ s ∈ support i, slotWeight s) = 120 := by
  decide +kernel

private theorem support_facts : ∀ i : Fin 1366,
    (supportSlots i).all (fun s ↦ covers i s && decide (slotGroup s = rowGroup i)) = true := by
  decide +kernel

theorem support_covers (i : Fin 1366) (s : Fin 690) (hs : s ∈ support i) :
    covers i s = true := by
  have h := List.all_eq_true.mp (support_facts i) s (List.mem_toFinset.mp hs)
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem covers_group (i : Fin 1366) (s : Fin 690) (hs : s ∈ support i) :
    slotGroup s = rowGroup i := by
  have h := List.all_eq_true.mp (support_facts i) s (List.mem_toFinset.mp hs)
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem group_weights : (∑ s ∈ slots 0, slotWeight s) = 450 ∧
    (∑ s ∈ slots 1, slotWeight s) = 7560 ∧
    (∑ s ∈ slots 2, slotWeight s) = 10500 ∧
    (∑ s ∈ slots 3, slotWeight s) = 1800 := by
  decide +kernel

theorem selected_group_budget (selected : Finset (Fin 1366))
    (hdisjoint : (↑selected : Set (Fin 1366)).PairwiseDisjoint support) (g : ℕ) :
    120 * (selected.filter fun i ↦ rowGroup i = g).card ≤ ∑ s ∈ slots g, slotWeight s := by
  let chosen := selected.filter fun i ↦ rowGroup i = g
  have hpair : (↑chosen : Set (Fin 1366)).PairwiseDisjoint support := by
    intro i hi j hj hij
    exact hdisjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  have hsub : chosen.biUnion support ⊆ slots g := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
    have hc := covers_group i s hsi
    have hg := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.trans hg⟩
  have hsum : (∑ s ∈ chosen.biUnion support, slotWeight s) = 120 * chosen.card := by
    rw [Finset.sum_biUnion hpair]
    simp_rw [support_weight]
    simp [Nat.mul_comm]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := slotWeight) hsub
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [hsum] at h
  exact h

theorem selected_card_le_168 (selected : Finset (Fin 1366))
    (hdisjoint : (↑selected : Set (Fin 1366)).PairwiseDisjoint support) :
    selected.card ≤ 168 := by
  have h0 := selected_group_budget selected hdisjoint 0
  have h1 := selected_group_budget selected hdisjoint 1
  have h2 := selected_group_budget selected hdisjoint 2
  have h3 := selected_group_budget selected hdisjoint 3
  rw [group_weights.1] at h0
  rw [group_weights.2.1] at h1
  rw [group_weights.2.2.1] at h2
  rw [group_weights.2.2.2] at h3
  have hcount := Finset.card_eq_sum_card_fiberwise (s := selected) (t := Finset.range 4)
    (f := rowGroup) (fun i _ ↦ Finset.mem_range.mpr (row_group_bound i))
  norm_num [Finset.sum_range_succ] at hcount
  omega

#print axioms selected_card_le_168

end JSP000404Research.FifteenPhase.Sparse
