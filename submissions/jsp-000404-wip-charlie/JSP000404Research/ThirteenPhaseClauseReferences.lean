import JSP000404Research.ThirteenPhaseCNFSemantics
import JSP000404Research.ThirteenPhaseProjectedLookup

/-!
# Total semantic references for the retained C13 initial clauses

References are generated data, not trusted evidence: the interpreted formula must
be kernel-checked equal to the exact LRAT formula. Out-of-range lookups return a
proved obstruction or a tautology, so a malformed index cannot assume a clause.
-/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 4096

inductive ClauseReference (k : ℕ) where
  | projected (batch index : ℕ)
  | six (index : Fin 52)
  | cover (index : Fin k)
  | counter (index : ℕ)

def tautology : Sat.Clause := [Sat.Literal.pos 0, Sat.Literal.neg 0]

theorem tautology_satisfied (v : Sat.Valuation) : v.satisfies tautology := fun hn hp ↦ hn hp

def interpretReference {k n : ℕ} (hn : 0 < n)
    (batches : List (List Projected.Certificate))
    (active : Finset (Fin 520)) (slots : Fin k → Fin 182) (input : Fin n → Fin k)
    (limit : ℕ) : ClauseReference k → Sat.Clause
  | .projected b i => negativeRows (Projected.certificateLookup batches b i).rows
  | .six i => negativeRows (sixCoreRows i)
  | .cover i => coverClause active (slots i) (520 + i.val)
  | .counter i =>
    (ElevenPhase.sequentialClauses
      (fun j ↦ 520 + (input ⟨j % n, Nat.mod_lt _ hn⟩).val) (520 + k) n limit)[i]?.getD tautology

theorem reference_satisfied {V : Type*} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (codes : V → Fin 520) (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (batches : List (List Projected.Certificate))
    (hvalid : ∀ xs ∈ batches, ∀ c ∈ xs, c.Valid)
    (selected active : Finset (Fin 520)) (hactive : selected ⊆ active)
    (hvertices : ∀ r ∈ selected, ∃ v, codes v = r)
    (slots : Fin k → Fin 182) (input : Fin n → Fin k) (limit : ℕ)
    (hbound : ElevenPhase.prefixCount
      (WeightedMissing.inputBit hn input (missingSlotBit slots selected)) n ≤ limit)
    (reference : ClauseReference k) :
    (WeightedMissing.valuation hk hn input (missingSlotBit slots selected)
      (fun r ↦ r ∈ selected) limit).satisfies
      (interpretReference hn batches active slots input limit reference) := by
  let v := WeightedMissing.valuation hk hn input (missingSlotBit slots selected)
    (fun r ↦ r ∈ selected) limit
  have hrow (r : Fin 520) (hr : v r.val) : ∃ x, codes x = r :=
    hvertices r ((WeightedMissing.valuation_row hk hn input _ _ limit r).mp hr)
  cases reference with
  | projected b i =>
    exact projected_clause_satisfied codes phase hshared hcoherent v hrow _
      (Projected.certificateLookup_valid batches hvalid b i)
  | six i => exact six_clause_satisfied codes phase hshared hcoherent v hrow i
  | cover i => exact cover_clause_satisfied hk hn slots input selected active hactive limit i
  | counter i =>
    exact Projected.property_getD v.satisfies _ tautology
      (WeightedMissing.counter_satisfied hk hn input _ _ limit hbound).prop
      (tautology_satisfied v) i

theorem references_satisfied {V : Type*} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (codes : V → Fin 520) (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (batches : List (List Projected.Certificate))
    (hvalid : ∀ xs ∈ batches, ∀ c ∈ xs, c.Valid)
    (selected active : Finset (Fin 520)) (hactive : selected ⊆ active)
    (hvertices : ∀ r ∈ selected, ∃ v, codes v = r)
    (slots : Fin k → Fin 182) (input : Fin n → Fin k) (limit : ℕ)
    (hbound : ElevenPhase.prefixCount
      (WeightedMissing.inputBit hn input (missingSlotBit slots selected)) n ≤ limit)
    (references : List (ClauseReference k)) :
    (WeightedMissing.valuation hk hn input (missingSlotBit slots selected)
      (fun r ↦ r ∈ selected) limit).satisfies_fmla
      (references.map (interpretReference hn batches active slots input limit)) := by
  constructor
  intro clause hclause
  obtain ⟨reference, _, rfl⟩ := List.mem_map.mp hclause
  exact reference_satisfied hk hn codes phase hshared hcoherent batches hvalid
    selected active hactive hvertices slots input limit hbound reference

#print axioms references_satisfied

end JSP000404Research.ThirteenPhase
