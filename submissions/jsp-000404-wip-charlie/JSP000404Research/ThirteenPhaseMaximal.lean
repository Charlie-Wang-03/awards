import JSP000404Research.ThirteenPhaseData

namespace JSP000404Research.ThirteenPhase

def occupied (r : Fin 13 → Option Bool) : Finset (Fin 13) :=
  Finset.univ.filter fun c ↦ (r c).isSome

theorem extends_self (r : Fin 13 → Option Bool) : Extends r r := by
  intro c b h
  exact h

theorem extends_update {r s : Fin 13 → Option Bool} (h : Extends r s)
    {c : Fin 13} (hc : s c = none) (b : Bool) :
    Extends r (Function.update s c (some b)) := by
  intro d bit hd
  by_cases hdc : d = c
  · subst d
    have he := h c bit hd
    simp [hc] at he
  · simpa [Function.update, hdc] using h d bit hd

theorem occupied_update {s : Fin 13 → Option Bool} {c : Fin 13}
    (hc : s c = none) (b : Bool) :
    (occupied (Function.update s c (some b))).card = (occupied s).card + 1 := by
  have hset : occupied (Function.update s c (some b)) = insert c (occupied s) := by
    ext d
    by_cases hdc : d = c
    · subst d
      simp [occupied]
    · simp [occupied, Function.update, hdc]
  have hnot : c ∉ occupied s := by simp [occupied, hc]
  rw [hset, Finset.card_insert_of_notMem hnot]

theorem exists_locally_maximal_extension (r : Fin 13 → Option Bool) (hr : LocalValid r) :
    ∃ s : Fin 13 → Option Bool, LocalValid s ∧ Extends r s ∧
      ∀ c, s c = none → ∀ b, ¬LocalValid (Function.update s c (some b)) := by
  classical
  let candidates : Finset (Fin 13 → Option Bool) :=
    Finset.univ.filter fun s ↦ LocalValid s ∧ Extends r s
  have hnonempty : candidates.Nonempty := ⟨r, by simp [candidates, hr, extends_self]⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates (fun s ↦ (occupied s).card) hnonempty
  obtain ⟨hsvalid, hsextends⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, hsvalid, hsextends, ?_⟩
  intro c hc b hb
  have hu : Function.update s c (some b) ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hb, extends_update hsextends hc b⟩
  have hm := hmax _ hu
  rw [occupied_update hc b] at hm
  omega

private def prev (c : Fin 13) : Fin 13 := ⟨(c.val + 12) % 13, by omega⟩

private theorem next_eq_iff : ∀ c d : Fin 13, next d = c ↔ d = prev c := by
  decide +kernel

private theorem update_valid_if_neighbours {r : Fin 13 → Option Bool} (hr : LocalValid r)
    (c : Fin 13) (b : Bool) (hout : r (next c) ≠ some b)
    (hin : ∀ d, next d = c → r d ≠ some b) :
    LocalValid (Function.update r c (some b)) := by
  have hnext : ∀ e : Fin 13, next e ≠ e := by decide +kernel
  intro d a hd hdn
  by_cases hdc : d = c
  · subst d
    have hba : b = a := by simpa using hd
    subst a
    have he : r (next c) = some b := by
      simpa only [Function.update_of_ne (hnext c)] using hdn
    exact hout he
  · have hd' : r d = some a := by simpa only [Function.update_of_ne hdc] using hd
    by_cases hnc : next d = c
    · have hba : b = a := by
        simpa only [hnc, Function.update_self, Option.some.injEq] using hdn
      subst a
      exact hin d hnc hd'
    · have hn' : r (next d) = some a := by
        simpa only [Function.update_of_ne hnc] using hdn
      exact hr d a hd' hn'

private def TripleValid (a b c : Option Bool) : Prop :=
  (∀ bit, b = some bit → a ≠ some bit ∧ c ≠ some bit) ∧
  (b = none → (a = some false ∧ c = some true) ∨ (a = some true ∧ c = some false))

private instance (a b c : Option Bool) : Decidable (TripleValid a b c) :=
  inferInstanceAs (Decidable
    ((∀ bit, b = some bit → a ≠ some bit ∧ c ≠ some bit) ∧
      (b = none → (a = some false ∧ c = some true) ∨ (a = some true ∧ c = some false))))

private theorem triple_valid_of_maximal (r : Fin 13 → Option Bool) (hr : LocalValid r)
    (hm : ∀ c, r c = none → ∀ b, ¬LocalValid (Function.update r c (some b)))
    (c : Fin 13) : TripleValid (r (prev c)) (r c) (r (next c)) := by
  have hp : next (prev c) = c := (next_eq_iff c (prev c)).mpr rfl
  constructor
  · intro b hb
    refine ⟨?_, hr c b hb⟩
    intro hprev
    exact hr (prev c) b hprev (by simpa only [hp] using hb)
  · intro hc
    have needed (b : Bool) : r (prev c) = some b ∨ r (next c) = some b := by
      by_contra hn
      have hn' : r (prev c) ≠ some b ∧ r (next c) ≠ some b := not_or.mp hn
      apply hm c hc b
      apply update_valid_if_neighbours hr c b hn'.2
      intro d hd
      simpa only [(next_eq_iff c d).mp hd] using hn'.1
    rcases needed false with hf | hf <;> rcases needed true with ht | ht
    · simp [hf] at ht
    · exact Or.inl ⟨hf, ht⟩
    · exact Or.inr ⟨ht, hf⟩
    · simp [hf] at ht

-- As in the eleven-phase proof, prune by local maximality before extending a prefix.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 8192 in
private theorem catalog_pruned : ∀ a0 a1 a2 : Option Bool, TripleValid a0 a1 a2 →
    ∀ a3, TripleValid a1 a2 a3 →
    ∀ a4, TripleValid a2 a3 a4 →
    ∀ a5, TripleValid a3 a4 a5 →
    ∀ a6, TripleValid a4 a5 a6 →
    ∀ a7, TripleValid a5 a6 a7 →
    ∀ a8, TripleValid a6 a7 a8 →
    ∀ a9, TripleValid a7 a8 a9 →
    ∀ a10, TripleValid a8 a9 a10 →
    ∀ a11, TripleValid a9 a10 a11 →
    ∀ a12, TripleValid a10 a11 a12 →
    TripleValid a11 a12 a0 → TripleValid a12 a0 a1 →
    ∃ i : Fin 520,
      Extends ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] (row i) := by
  decide +kernel

theorem catalog_of_locally_maximal : ∀ r : Fin 13 → Option Bool, LocalValid r →
    (∀ c, r c = none → ∀ b, ¬LocalValid (Function.update r c (some b))) →
    ∃ i : Fin 520, Extends r (row i) := by
  intro r hr hm
  have ht := triple_valid_of_maximal r hr hm
  have h := catalog_pruned (r 0) (r 1) (r 2) (ht 1) (r 3) (ht 2) (r 4) (ht 3)
    (r 5) (ht 4) (r 6) (ht 5) (r 7) (ht 6) (r 8) (ht 7) (r 9) (ht 8) (r 10)
    (ht 9) (r 11) (ht 10) (r 12) (ht 11) (ht 12) (ht 0)
  have heq : ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10, r 11, r 12] = r := by
    funext c
    fin_cases c <;> rfl
  simpa only [heq] using h

theorem catalog_completion (r : Fin 13 → Option Bool) (hr : LocalValid r) :
    ∃ i : Fin 520, Extends r (row i) := by
  obtain ⟨s, hs, hrs, hmax⟩ := exists_locally_maximal_extension r hr
  obtain ⟨i, hsi⟩ := catalog_of_locally_maximal s hs hmax
  exact ⟨i, fun c b h ↦ hsi c b (hrs c b h)⟩

#print axioms exists_locally_maximal_extension
#print axioms catalog_completion

end JSP000404Research.ThirteenPhase
