import JSP000404Research.ThirteenPhaseCover
import JSP000404Research.ThirteenPhaseProjectedCore
import JSP000404Research.ThirteenPhaseSixCore
import JSP000404Research.WeightedMissingCounter

/-! Semantic clauses for the C13 refutations, with actual selected-row witnesses. -/

namespace JSP000404Research.ThirteenPhase

open ElevenPhase (satisfies_pos_member satisfies_neg_member satisfies_mapped_negative)

set_option maxRecDepth 4096

def negativeRows (rows : List (Fin 520)) : Sat.Clause :=
  rows.map fun r ↦ Sat.Literal.neg r.val

theorem negativeRows_satisfied (v : Sat.Valuation) (rows : List (Fin 520))
    (h : ¬∀ r ∈ rows, v r.val) : v.satisfies (negativeRows rows) := by
  have hnat : ¬∀ n ∈ rows.map Fin.val, v n := by
    intro hall
    apply h
    intro r hr
    exact hall r.val (List.mem_map.mpr ⟨r, hr, rfl⟩)
  simpa only [negativeRows, List.map_map, Function.comp_def] using
    satisfies_mapped_negative v (rows.map Fin.val) hnat

theorem projected_clause_satisfied {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (v : Sat.Valuation) (hrow : ∀ r : Fin 520, v r.val → ∃ x, codes x = r)
    (certificate : Projected.Certificate) (hvalid : certificate.Valid) :
    v.satisfies (negativeRows certificate.rows) := by
  apply negativeRows_satisfied
  intro hall
  exact Projected.certificate_not_coherent codes phase hshared hcoherent certificate hvalid
    (fun r hr ↦ hrow r (hall r hr))

theorem six_clause_satisfied {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (v : Sat.Valuation) (hrow : ∀ r : Fin 520, v r.val → ∃ x, codes x = r)
    (i : Fin 52) : v.satisfies (negativeRows (sixCoreRows i)) := by
  apply negativeRows_satisfied
  intro hall
  exact six_core_rows_not_coherent codes phase hshared hcoherent i
    (fun r hr ↦ hrow r (hall r hr))

def coverRows (active : Finset (Fin 520)) (slot : Fin 182) : List (Fin 520) :=
  (List.finRange 520).filter fun r ↦ r ∈ active ∧ covers r slot = true

def coverClause (active : Finset (Fin 520)) (slot : Fin 182) (missingVar : ℕ) : Sat.Clause :=
  Sat.Literal.pos missingVar :: (coverRows active slot).map fun r ↦ Sat.Literal.pos r.val

def missingSlotBit {k : ℕ} (slots : Fin k → Fin 182) (selected : Finset (Fin 520))
    (i : Fin k) : Bool := decide (slots i ∉ selected.biUnion support)

theorem cover_clause_satisfied {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (slots : Fin k → Fin 182) (input : Fin n → Fin k)
    (selected active : Finset (Fin 520)) (hactive : selected ⊆ active)
    (limit : ℕ) (s : Fin k) :
    (WeightedMissing.valuation hk hn input (missingSlotBit slots selected)
      (fun r ↦ r ∈ selected) limit).satisfies (coverClause active (slots s) (520 + s.val)) := by
  classical
  let v := WeightedMissing.valuation hk hn input (missingSlotBit slots selected)
    (fun r ↦ r ∈ selected) limit
  by_cases hmiss : slots s ∉ selected.biUnion support
  · apply satisfies_pos_member v _ (520 + s.val) (by simp [coverClause])
    apply (WeightedMissing.valuation_missing hk hn input _ _ limit s).mpr
    simp [missingSlotBit, hmiss]
  · have hcovered : slots s ∈ selected.biUnion support := not_not.mp hmiss
    obtain ⟨r, hr, hs⟩ := Finset.mem_biUnion.mp hcovered
    apply satisfies_pos_member v _ r.val
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨r, ?_, rfl⟩
      simp only [coverRows, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hactive hr, (Finset.mem_filter.mp hs).2⟩
    · exact (WeightedMissing.valuation_row hk hn input _ _ limit r).mpr hr

#print axioms projected_clause_satisfied
#print axioms six_clause_satisfied
#print axioms cover_clause_satisfied

end JSP000404Research.ThirteenPhase
