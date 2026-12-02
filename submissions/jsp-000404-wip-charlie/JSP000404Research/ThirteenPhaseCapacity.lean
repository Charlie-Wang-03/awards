import JSP000404Research.ThirteenPhaseExtension
import JSP000404Research.ThirteenPhasePackingLogic

/-! Capacity eighty for coherent proper partial rows on thirteen phases. -/

namespace JSP000404Research.ThirteenPhase

theorem card_le_eighty_of_coherent_rows {V : Type*} [Fintype V]
    (r : V → Fin 13 → Option Bool) (hvalid : ∀ v, OddWire.PartialValid (r v))
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) : Fintype.card V ≤ 80 := by
  classical
  obtain ⟨code, hinjective, _, hsharedCode, hcoherentCode, hdisjoint⟩ :=
    exists_coherent_catalog_representation r hvalid phase hshared hcoherent
  have hbound := selected_card_le_eighty code phase hsharedCode hcoherentCode
    (Finset.univ.image code) (by
      intro i hi
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
      exact ⟨v, hv⟩) hdisjoint
  simpa only [Finset.card_image_of_injective _ hinjective, Finset.card_univ] using hbound

#print axioms card_le_eighty_of_coherent_rows

end JSP000404Research.ThirteenPhase
