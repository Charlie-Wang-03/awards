import JSP000404Research.ElevenPhaseCatalog
import JSP000404Research.ElevenPhaseCountTransport
import JSP000404Research.ElevenPhaseObstructionSets

/-!
# Capacity forty for coherent eleven-phase rows

Complete each partial row without changing its prescribed event values. Distinct rows
remain separated. Their disjoint weighted supports force the saturation counts whenever
there are at least forty-one rows. Those counts and triple coherence contradict the
kernel-checked packing certificate.
-/

namespace JSP000404Research.ElevenPhase

theorem Shared.mono {r s r' s' : Fin 11 → Option Bool} {c : Fin 11}
    (hr : Extends r r') (hs : Extends s s') (h : Shared r s c) : Shared r' s' c := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨hr c true ha, hs c false hb⟩
  · exact Or.inr ⟨hr c false ha, hs c true hb⟩

theorem before_eq_of_shared_extension {r s r' : Fin 11 → Option Bool} {c : Fin 11}
    (hr : Extends r r') (h : Shared r s c) : before r' c = before r c := by
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
  · simp only [before, hr c true ha, ha]
  · simp only [before, hr c false ha, ha]

theorem coherent_of_extensions {V : Type*} {r s : V → Fin 11 → Option Bool}
    {phase : V → V → Fin 11} (hextends : ∀ v, Extends (r v) (s v))
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) : Coherent s phase := by
  intro a b c hab hac hbc
  rw [before_eq_of_shared_extension (hextends a) (hshared a b hab),
    before_eq_of_shared_extension (hextends a) (hshared a c hac),
    before_eq_of_shared_extension (hextends b) (hshared b c hbc)]
  exact hcoherent a b c hab hac hbc

theorem card_le_forty_of_coherent_rows {V : Type*} [Fintype V]
    (r : V → Fin 11 → Option Bool) (hvalid : ∀ v, OddWire.PartialValid (r v))
    (phase : V → V → Fin 11)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) : Fintype.card V ≤ 40 := by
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
  let selected (i : Fin 198) : Bool := decide (∃ v, code v = i)
  have hselected : selectedSet selected = Finset.univ.image code := by
    ext i
    simp [selectedSet, selected]
  have hcard : (selectedSet selected).card = Fintype.card V := by
    rw [hselected, Finset.card_image_of_injective _ hcode, Finset.card_univ]
  have hsepSelected : ∀ i j, i ≠ j → selected i = true → selected j = true →
      Separated i j := by
    intro i j hij hi hj
    obtain ⟨v, hv⟩ : ∃ v, code v = i := by simpa [selected] using hi
    obtain ⟨w, hw⟩ : ∃ w, code w = j := by simpa [selected] using hj
    have hvw : v ≠ w := by rintro rfl; exact hij (hv.symm.trans hw)
    simpa only [hv, hw] using hsep v w hvw
  have hdisjoint : (↑(selectedSet selected) : Set (Fin 198)).PairwiseDisjoint support := by
    intro i hi j hj hij
    have hsi := (Finset.mem_filter.mp hi).2
    have hsj := (Finset.mem_filter.mp hj).2
    apply Finset.disjoint_left.mpr
    intro slot hslotI hslotJ
    have hfalse := separated_disjoint_covers i j (hsepSelected i j hij hsi hsj) slot
      (Finset.mem_filter.mp hslotI).2
    have htrue := (Finset.mem_filter.mp hslotJ).2
    exact Bool.noConfusion (htrue.symm.trans hfalse)
  by_contra hlarge
  have hsize : 41 ≤ (selectedSet selected).card := by omega
  obtain ⟨hlong, hspecial, hmedium, hhigh, hcross⟩ :=
    saturation_counts selected hdisjoint hsize
  apply packing_contradiction_of_counts selected
  · intro i j hi hj hij hn ⟨hsi, hsj⟩
    apply hn
    apply hsepSelected _ _ _ hsi hsj
    intro heq
    have hval := congrArg Fin.val heq
    simp only [rowIndex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    omega
  · exact selected_avoids_obstructionSets code phase hsharedCode hcoherentCode
  · exact high341_covered selected hspecial
  · simpa only [long_prefix_eq] using hlong
  · simpa only [medium_prefix_eq] using hmedium
  · simpa only [high_prefix_eq] using hhigh
  · intro h m hh hm h1 h2
    exact missing_cross_exclusion selected hcross hh hm h1 h2

#print axioms card_le_forty_of_coherent_rows

end JSP000404Research.ElevenPhase
