import JSP000404Research.PhaseDomainPropagation

/-!
# Phase-first decision procedure for propagation certificates

Test the fixed coordinate before inspecting a candidate's other constraints. The
decision procedure is transported through a proved equivalence and changes no
definition or soundness theorem in the propagation model.
-/

namespace JSP000404Research.PhaseDomainPropagation

variable {V P : Type*}

instance (priority := 2000) supportedPhaseFirst [Fintype P] [DecidableEq P]
    (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) [DecidablePred relation] (k : Fin 3) (p : P) :
    Decidable (Supported domain edges relation k p) :=
  decidable_of_iff (∃ x, x k = p ∧ Compatible domain edges relation x) (by
    simp only [Supported, and_comm])

instance (priority := 2000) validTracePhaseFirst
    [DecidableEq V] [Fintype P] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    [∀ c, DecidablePred (relation c)] (domain : V → Finset P) (steps : List (Step C P)) :
    Decidable (ValidTrace edges relation domain steps) := by
  induction steps generalizing domain with
  | nil => exact isTrue trivial
  | cons step rest ih =>
    exact @instDecidableAnd _ _
      (inferInstanceAs (Decidable (¬Supported domain (edges step.constraint)
        (relation step.constraint) step.coordinate step.phase))) (ih _)

end JSP000404Research.PhaseDomainPropagation
