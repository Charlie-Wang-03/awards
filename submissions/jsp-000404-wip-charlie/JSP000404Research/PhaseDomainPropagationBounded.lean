import JSP000404Research.PhaseDomainPropagation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Enumerate current domains instead of the full phase cube

The finite equivalence below restricts triangle search to the surviving pair domains.
Both positive and negative decisions are transported through that proved equivalence.
-/

namespace JSP000404Research.PhaseDomainPropagation

variable {V P : Type*}

theorem exists_compatible_and_iff (domain : V → Finset P) (edges : Fin 3 → V)
    (relation extra : (Fin 3 → P) → Prop) :
    (∃ x, Compatible domain edges relation x ∧ extra x) ↔
      ∃ a ∈ domain (edges 0), ∃ b ∈ domain (edges 1), ∃ c ∈ domain (edges 2),
        relation ![a, b, c] ∧ extra ![a, b, c] := by
  constructor
  · rintro ⟨x, ⟨hd, hr⟩, hx⟩
    have heq : ![x 0, x 1, x 2] = x := by
      funext j
      fin_cases j <;> rfl
    refine ⟨x 0, hd 0, x 1, hd 1, x 2, hd 2, ?_, ?_⟩
    · simpa only [heq] using hr
    · simpa only [heq] using hx
  · rintro ⟨a, ha, b, hb, c, hc, hr, hx⟩
    refine ⟨![a, b, c], ⟨?_, hr⟩, hx⟩
    intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc

theorem exists_compatible_iff (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) :
    (∃ x, Compatible domain edges relation x) ↔
      ∃ a ∈ domain (edges 0), ∃ b ∈ domain (edges 1), ∃ c ∈ domain (edges 2),
        relation ![a, b, c] := by
  simpa using exists_compatible_and_iff domain edges relation (fun _ ↦ True)

instance (priority := 3000) compatibleExistsFromDomains [DecidableEq P]
    (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) [DecidablePred relation] :
    Decidable (∃ x, Compatible domain edges relation x) :=
  decidable_of_iff
    (∃ a ∈ domain (edges 0), ∃ b ∈ domain (edges 1), ∃ c ∈ domain (edges 2),
      relation ![a, b, c]) (exists_compatible_iff domain edges relation).symm

instance (priority := 3000) supportedFromDomains [DecidableEq P]
    (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) [DecidablePred relation] (k : Fin 3) (p : P) :
    Decidable (Supported domain edges relation k p) :=
  decidable_of_iff
    (∃ a ∈ domain (edges 0), ∃ b ∈ domain (edges 1), ∃ c ∈ domain (edges 2),
      relation ![a, b, c] ∧ ![a, b, c] k = p)
    (exists_compatible_and_iff domain edges relation (fun x ↦ x k = p)).symm

instance (priority := 3000) validTraceFromDomains
    [DecidableEq V] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    [∀ c, DecidablePred (relation c)] (domain : V → Finset P) (steps : List (Step C P)) :
    Decidable (ValidTrace edges relation domain steps) := by
  induction steps generalizing domain with
  | nil => exact isTrue trivial
  | cons step rest ih =>
    exact @instDecidableAnd _ _
      (inferInstanceAs (Decidable (¬Supported domain (edges step.constraint)
        (relation step.constraint) step.coordinate step.phase))) (ih _)

#print axioms exists_compatible_and_iff

end JSP000404Research.PhaseDomainPropagation
