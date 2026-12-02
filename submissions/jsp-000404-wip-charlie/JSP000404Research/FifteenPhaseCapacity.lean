import JSP000404Research.FifteenPhaseCatalog

/-! A capacity-168 bound for separated proper partial rows on fifteen phases. -/

namespace JSP000404Research.FifteenPhase

open Sparse

theorem card_le_168_of_rows {V : Type*} [Fintype V]
    (r : V → Fin 15 → Option Bool) (hvalid : ∀ v, OddWire.PartialValid (r v))
    (hsep : ∀ v w, v ≠ w → ∃ c a b, r v c = some a ∧ r w c = some b ∧ a ≠ b) :
    Fintype.card V ≤ 168 := by
  classical
  choose code hcode using fun v ↦ catalog_completion (r v) (localValid_of_partialValid (hvalid v))
  have hinjective : Function.Injective code := by
    intro v w heq
    by_contra hvw
    obtain ⟨c, a, b, ha, hb, hab⟩ := hsep v w hvw
    have h := (hcode v c a ha).symm.trans (by simpa only [heq] using hcode w c b hb)
    exact hab (Option.some.inj h)
  let selected := Finset.univ.image code
  have hdisjoint : (↑selected : Set (Fin 1366)).PairwiseDisjoint support := by
    intro i hi j hj hij
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hj
    have hvw : v ≠ w := fun h ↦ hij (congrArg code h)
    obtain ⟨c, a, b, ha, hb, hab⟩ := hsep v w hvw
    have hseparated := (separated_iff_rows (code v) (code w)).mpr
      ⟨c, a, b, hcode v c a ha, hcode w c b hb, hab⟩
    apply Finset.disjoint_left.mpr
    intro slot hv hw
    have hf := separated_disjoint_covers (code v) (code w) hseparated slot
      (support_covers _ _ hv)
    exact Bool.false_ne_true (hf.symm.trans (support_covers _ _ hw))
  have h := selected_card_le_168 selected hdisjoint
  simpa only [selected, Finset.card_image_of_injective _ hinjective, Finset.card_univ] using h

#print axioms card_le_168_of_rows

end JSP000404Research.FifteenPhase
