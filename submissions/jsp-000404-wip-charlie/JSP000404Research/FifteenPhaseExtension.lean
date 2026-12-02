import JSP000404Research.FifteenPhaseCatalog
import JSP000404Research.FifteenPhaseMaximal
import JSP000404Research.FifteenPhaseSparseCover
import JSP000404Research.FifteenPhaseCoherence

/-! Complete all partial C15 rows while preserving every specified shared event and triple. -/

namespace JSP000404Research.FifteenPhase

theorem Shared.mono {r s r' s' : Fin 15 → Option Bool} {c : Fin 15}
    (hr : Extends r r') (hs : Extends s s') (h : Shared r s c) : Shared r' s' c := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨hr c true ha, hs c false hb⟩
  · exact Or.inr ⟨hr c false ha, hs c true hb⟩

theorem before_eq_of_shared_extension {r s r' : Fin 15 → Option Bool} {c : Fin 15}
    (hr : Extends r r') (h : Shared r s c) : before r' c = before r c := by
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
  · simp only [before, hr c true ha, ha]
  · simp only [before, hr c false ha, ha]

theorem coherent_of_extensions {V : Type*} {r s : V → Fin 15 → Option Bool}
    {phase : V → V → Fin 15} (hextends : ∀ v, Extends (r v) (s v))
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) : Coherent s phase := by
  intro a b c hab hac hbc
  rw [before_eq_of_shared_extension (hextends a) (hshared a b hab),
    before_eq_of_shared_extension (hextends a) (hshared a c hac),
    before_eq_of_shared_extension (hextends b) (hshared b c hbc)]
  exact hcoherent a b c hab hac hbc

theorem exists_coherent_catalog_representation {V : Type*} [Fintype V]
    (r : V → Fin 15 → Option Bool) (hvalid : ∀ v, OddWire.PartialValid (r v))
    (phase : V → V → Fin 15)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) :
    ∃ code : V → Fin 1366, Function.Injective code ∧
      (∀ v, Extends (r v) (row (code v))) ∧
      (∀ v w, v ≠ w → Shared (row (code v)) (row (code w)) (phase v w)) ∧
      Coherent (fun v ↦ row (code v)) phase ∧
      (↑(Finset.univ.image code) : Set (Fin 1366)).PairwiseDisjoint Sparse.support := by
  classical
  choose code hextends using fun v ↦ catalog_completion (r v)
    (localValid_of_partialValid (hvalid v))
  have hsharedCode (v w : V) (hvw : v ≠ w) :
      Shared (row (code v)) (row (code w)) (phase v w) :=
    (hshared v w hvw).mono (hextends v) (hextends w)
  have hcoherentCode : Coherent (fun v ↦ row (code v)) phase :=
    coherent_of_extensions hextends hshared hcoherent
  have hsep (v w : V) (hvw : v ≠ w) : Separated (code v) (code w) := by
    apply (separated_iff_rows _ _).mpr
    rcases hsharedCode v w hvw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨phase v w, true, false, ha, hb, by decide⟩
    · exact ⟨phase v w, false, true, ha, hb, by decide⟩
  have hcode : Function.Injective code := by
    intro v w heq
    by_contra hvw
    obtain ⟨c, a, b, ha, hb, hab⟩ := (separated_iff_rows _ _).mp (hsep v w hvw)
    rw [heq] at ha
    exact hab (Option.some.inj (ha.symm.trans hb))
  refine ⟨code, hcode, hextends, hsharedCode, hcoherentCode, ?_⟩
  intro i hi j hj hij
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hj
  have hvw : v ≠ w := fun h ↦ hij (congrArg code h)
  apply Finset.disjoint_left.mpr
  intro slot hslotI hslotJ
  have hfalse := separated_disjoint_covers _ _ (hsep v w hvw) slot
    (Sparse.support_covers _ _ hslotI)
  have htrue := Sparse.support_covers _ _ hslotJ
  exact Bool.noConfusion (htrue.symm.trans hfalse)

#print axioms exists_coherent_catalog_representation

end JSP000404Research.FifteenPhase
