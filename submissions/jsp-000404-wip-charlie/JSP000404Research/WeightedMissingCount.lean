import JSP000404Research.WeightedMissingCounter

/-! Convert repeated counter inputs to the exact weight of missing cover slots. -/

namespace JSP000404Research.WeightedMissing

open scoped BigOperators
open ElevenPhase

theorem prefix_eq_missing_weight {S : Type*} [Fintype S] [DecidableEq S]
    {k n : ℕ} (hn : 0 < n) (slots : Fin k → S) (input : Fin n → Fin k)
    (group covered : Finset S) (weight : S → ℕ)
    (hgroup : ∀ i, slots (input i) ∈ group)
    (hfiber : ∀ s ∈ group,
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ slots (input i) = s).card = weight s) :
    prefixCount (inputBit hn input (fun i ↦ decide (slots i ∉ covered))) n =
      ∑ s ∈ group \ covered, weight s := by
  have hprefix : prefixCount (inputBit hn input (fun i ↦ decide (slots i ∉ covered))) n =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ slots (input i) ∉ covered).card := by
    simp only [prefixCount, ← Fin.sum_univ_eq_sum_range, Finset.card_filter,
      inputBit, Nat.mod_eq_of_lt (Fin.isLt _), decide_eq_true_eq]
  rw [hprefix]
  have hfilter : ((Finset.univ : Finset (Fin n)).filter fun i ↦ slots (input i) ∉ covered) =
      Finset.univ.filter (fun i ↦ slots (input i) ∈ group \ covered) := by
    ext i
    simp [hgroup i]
  rw [hfilter, ← Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.sum_congr rfl
  intro s hs
  exact hfiber s (Finset.mem_sdiff.mp hs).1

#print axioms prefix_eq_missing_weight

end JSP000404Research.WeightedMissing
