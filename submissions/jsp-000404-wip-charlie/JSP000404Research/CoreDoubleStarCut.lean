import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# A double-star inequality for a forbidden selected core

This Boolean counting lemma is unconditional. Applying it to a geometric core
still requires a separate proof that all vertices of that core cannot occur.
It does not assert any new capacity bound for the original problem.
-/

namespace JSP000404Research.CoreDoubleStarCut

open scoped BigOperators

variable {α β : Type*}

def count (s : Finset α) (p : α → Bool) : ℕ :=
  (s.filter fun i ↦ p i = true).card

theorem count_le (s : Finset α) (p : α → Bool) : count s p ≤ s.card := by
  exact Finset.card_filter_le _ _

theorem count_eq_iff (s : Finset α) (p : α → Bool) :
    count s p = s.card ↔ ∀ i ∈ s, p i = true := by
  exact Finset.card_filter_eq_iff

theorem count_add_lt_of_not_all (s : Finset α) (t : Finset β)
    (p : α → Bool) (q : β → Bool)
    (h : ¬ ((∀ i ∈ s, p i = true) ∧ ∀ j ∈ t, q j = true)) :
    count s p + count t q < s.card + t.card := by
  have hs := count_le s p
  have ht := count_le t q
  by_contra hle
  have heqs : count s p = s.card := by omega
  have heqt : count t q = t.card := by omega
  exact h ⟨(count_eq_iff s p).mp heqs, (count_eq_iff t q).mp heqt⟩

theorem double_star (a b : Bool) (s : Finset α) (t : Finset β)
    (p : α → Bool) (q : β → Bool)
    (h : ¬ (a = true ∧ b = true ∧ (∀ i ∈ s, p i = true) ∧
      ∀ j ∈ t, q j = true)) :
    (if a = true ∧ b = true then 1 else 0) +
        (if a = true then count s p else 0) +
        (if b = true then count t q else 0) ≤
      (if a = true then s.card else 0) + (if b = true then t.card else 0) := by
  cases a <;> cases b
  · simp
  · simpa using count_le t q
  · simpa using count_le s p
  · have hn : ¬ ((∀ i ∈ s, p i = true) ∧ ∀ j ∈ t, q j = true) := by
      intro hh
      exact h ⟨rfl, rfl, hh.1, hh.2⟩
    have hlt := count_add_lt_of_not_all s t p q hn
    simp only [and_self, ite_true]
    omega

#print axioms double_star

end JSP000404Research.CoreDoubleStarCut
