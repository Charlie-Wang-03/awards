import JSP000404Research.ThirteenPhaseProjectedBatch0

/-! Total lookup of checked certificates; even the fallback is a checked obstruction. -/

namespace JSP000404Research.ThirteenPhase.Projected

set_option maxRecDepth 4096

theorem property_getD {α : Type*} (P : α → Prop) (xs : List α) (fallback : α)
    (hxs : ∀ x ∈ xs, P x) (hfallback : P fallback) (i : ℕ) :
    P (xs[i]?.getD fallback) := by
  cases h : xs[i]? with
  | none => simpa only [h, Option.getD_none] using hfallback
  | some x =>
    simp only [h, Option.getD_some]
    exact hxs x (List.mem_of_getElem? h)

def defaultCertificate : Certificate := ⟨[88, 122], 88, 122⟩

theorem defaultCertificate_valid : defaultCertificate.Valid := by decide +kernel

def certificateLookup (batches : List (List Certificate)) (batch index : ℕ) : Certificate :=
  ((batches[batch]?.getD [defaultCertificate])[index]?).getD defaultCertificate

theorem certificateLookup_valid (batches : List (List Certificate))
    (hvalid : ∀ xs ∈ batches, ∀ c ∈ xs, c.Valid) (batch index : ℕ) :
    (certificateLookup batches batch index).Valid := by
  have hdefault : ∀ c ∈ [defaultCertificate], c.Valid := by
    intro c hc
    simpa only [List.mem_singleton.mp hc] using defaultCertificate_valid
  have hbatch := property_getD (fun xs : List Certificate ↦ ∀ c ∈ xs, c.Valid)
    batches [defaultCertificate] hvalid hdefault batch
  exact property_getD Certificate.Valid (batches[batch]?.getD [defaultCertificate])
    defaultCertificate hbatch defaultCertificate_valid index

#print axioms certificateLookup_valid

end JSP000404Research.ThirteenPhase.Projected
