import JSP000404Research.FifteenPhaseMaximal
import JSP000404Research.FifteenPhaseSparseCover

/-!
# Finite fifteen-phase catalog certificates

These statements verify row completion, weighted support, and separation directly in the
kernel. Their scope is the finite row model; no general geometric capacity is assumed.
-/

namespace JSP000404Research.FifteenPhase

open scoped BigOperators

set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem catalog_sparse_weighted_coverage : ∀ i : Fin 1366,
    (∑ slot ∈ Sparse.support i, slotWeight slot) = 120 := Sparse.support_weight

private theorem mask_bounds : ∀ i : Fin 1366,
    positiveMask i < 2 ^ 15 ∧ negativeMask i < 2 ^ 15 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem row_bits : ∀ (i : Fin 1366) (c : Fin 15),
    (row i c = some true ↔ (positiveMask i).testBit c.val = true) ∧
    (row i c = some false ↔ (negativeMask i).testBit c.val = true) := by
  decide +kernel

private theorem mask_intersection {p n : ℕ} (hp : p < 2 ^ 15) :
    p &&& n ≠ 0 ↔ ∃ c : Fin 15, p.testBit c.val = true ∧ n.testBit c.val = true := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hc
    have hc11 : c < 15 := by
      by_contra hn
      have hpow : 2 ^ 15 ≤ 2 ^ c := Nat.pow_le_pow_of_le (by decide) (by omega)
      have hge := Nat.ge_two_pow_of_testBit hc.1
      omega
    exact ⟨⟨c, hc11⟩, hc⟩
  · rintro ⟨c, hc, hn⟩ heq
    have h := congrArg (fun x : ℕ ↦ x.testBit c.val) heq
    simp [Nat.testBit_and, hc, hn] at h

theorem separated_iff_rows : ∀ i j : Fin 1366, Separated i j ↔
    ∃ c a b, row i c = some a ∧ row j c = some b ∧ a ≠ b := by
  intro i j
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨c, hc, hd⟩ := (mask_intersection (mask_bounds i).1).mp h
      exact ⟨c, true, false, (row_bits i c).1.mpr hc, (row_bits j c).2.mpr hd, by decide⟩
    · obtain ⟨c, hc, hd⟩ := (mask_intersection (mask_bounds i).2).mp h
      exact ⟨c, false, true, (row_bits i c).2.mpr hc, (row_bits j c).1.mpr hd, by decide⟩
  · rintro ⟨c, a, b, ha, hb, hab⟩
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · exact Or.inr ((mask_intersection (mask_bounds i).2).mpr
        ⟨c, (row_bits i c).2.mp ha, (row_bits j c).1.mp hb⟩)
    · exact Or.inl ((mask_intersection (mask_bounds i).1).mpr
        ⟨c, (row_bits i c).1.mp ha, (row_bits j c).2.mp hb⟩)
    · exact False.elim (hab rfl)

theorem separated_disjoint_covers : ∀ i j : Fin 1366, Separated i j →
    ∀ slot : Fin 690, covers i slot = true → covers j slot = false := by
  intro i j hsep slot hi
  apply Bool.eq_false_iff.mpr
  intro hj
  have hi' := of_decide_eq_true hi
  have hj' := of_decide_eq_true hj
  change slotMask slot &&& positiveMask i = positiveMask i ∧
    slotMask slot &&& negativeMask i = 0 at hi'
  change slotMask slot &&& positiveMask j = positiveMask j ∧
    slotMask slot &&& negativeMask j = 0 at hj'
  have hfirst : positiveMask i &&& negativeMask j = 0 := by
    rw [← hi'.1, Nat.and_comm (slotMask slot), Nat.and_assoc, hj'.2, Nat.and_zero]
  have hsecond : negativeMask i &&& positiveMask j = 0 := by
    rw [Nat.and_comm, ← hj'.1, Nat.and_comm (slotMask slot), Nat.and_assoc, hi'.2,
      Nat.and_zero]
  exact hsep.elim (fun h ↦ h hfirst) (fun h ↦ h hsecond)

#print axioms catalog_completion
#print axioms catalog_sparse_weighted_coverage
#print axioms separated_iff_rows
#print axioms separated_disjoint_covers

end JSP000404Research.FifteenPhase
