import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Sound deletion of unsupported triangle phases

The six-row C13 certificates repeatedly remove a pair phase that has no supporting
triangle assignment in the current domains. This module proves the invariant behind
those deletions. It does not assert that any particular finite trace is valid.
-/

namespace JSP000404Research.PhaseDomainPropagation

variable {V P : Type*}

def Realizes (domain : V → Finset P) (assignment : V → P) : Prop :=
  ∀ v, assignment v ∈ domain v

def Compatible (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) (localAssignment : Fin 3 → P) : Prop :=
  (∀ j, localAssignment j ∈ domain (edges j)) ∧ relation localAssignment

def Supported (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) (coordinate : Fin 3) (phase : P) : Prop :=
  ∃ localAssignment, Compatible domain edges relation localAssignment ∧
    localAssignment coordinate = phase

instance [DecidableEq P] (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) [DecidablePred relation] (x : Fin 3 → P) :
    Decidable (Compatible domain edges relation x) :=
  inferInstanceAs (Decidable ((∀ j, x j ∈ domain (edges j)) ∧ relation x))

instance [Fintype P] [DecidableEq P] (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) [DecidablePred relation] (k : Fin 3) (p : P) :
    Decidable (Supported domain edges relation k p) :=
  inferInstanceAs (Decidable (∃ x, Compatible domain edges relation x ∧ x k = p))

def erasePhase [DecidableEq V] [DecidableEq P]
    (domain : V → Finset P) (target : V) (phase : P) (v : V) : Finset P :=
  if v = target then (domain v).erase phase else domain v

theorem realizes_erasePhase [DecidableEq V] [DecidableEq P]
    (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop) (coordinate : Fin 3) (phase : P)
    (unsupported : ¬Supported domain edges relation coordinate phase)
    (assignment : V → P) (hdom : Realizes domain assignment)
    (hrel : relation (fun j ↦ assignment (edges j))) :
    Realizes (erasePhase domain (edges coordinate) phase) assignment := by
  intro v
  by_cases hv : v = edges coordinate
  · subst v
    have hne : assignment (edges coordinate) ≠ phase := by
      intro heq
      exact unsupported ⟨fun j ↦ assignment (edges j),
        ⟨fun j ↦ hdom (edges j), hrel⟩, heq⟩
    simpa [erasePhase] using
      And.intro hne (hdom (edges coordinate))
  · simpa [erasePhase, hv] using hdom v

theorem false_of_no_compatible (domain : V → Finset P) (edges : Fin 3 → V)
    (relation : (Fin 3 → P) → Prop)
    (empty : ¬∃ localAssignment, Compatible domain edges relation localAssignment)
    (assignment : V → P) (hdom : Realizes domain assignment)
    (hrel : relation (fun j ↦ assignment (edges j))) : False :=
  empty ⟨fun j ↦ assignment (edges j), fun j ↦ hdom (edges j), hrel⟩

structure Step (C P : Type*) where
  constraint : C
  coordinate : Fin 3
  phase : P

def run [DecidableEq V] [DecidableEq P] {C : Type*} (edges : C → Fin 3 → V)
    (domain : V → Finset P) : List (Step C P) → V → Finset P
  | [] => domain
  | step :: rest => run edges
      (erasePhase domain (edges step.constraint step.coordinate) step.phase) rest

def ValidTrace [DecidableEq V] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    (domain : V → Finset P) : List (Step C P) → Prop
  | [] => True
  | step :: rest =>
      ¬Supported domain (edges step.constraint) (relation step.constraint)
        step.coordinate step.phase ∧
      ValidTrace edges relation
        (erasePhase domain (edges step.constraint step.coordinate) step.phase) rest

instance [DecidableEq V] [Fintype P] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    [∀ c, DecidablePred (relation c)] (domain : V → Finset P) (steps : List (Step C P)) :
    Decidable (ValidTrace edges relation domain steps) := by
  induction steps generalizing domain with
  | nil => exact isTrue trivial
  | cons step rest ih =>
    exact @instDecidableAnd _ _
      (inferInstanceAs (Decidable (¬Supported domain (edges step.constraint)
        (relation step.constraint) step.coordinate step.phase))) (ih _)

theorem realizes_run [DecidableEq V] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    (domain : V → Finset P) (steps : List (Step C P))
    (valid : ValidTrace edges relation domain steps) (assignment : V → P)
    (hdom : Realizes domain assignment)
    (hrel : ∀ c, relation c (fun j ↦ assignment (edges c j))) :
    Realizes (run edges domain steps) assignment := by
  induction steps generalizing domain with
  | nil => exact hdom
  | cons step rest ih =>
    exact ih _ valid.2 (realizes_erasePhase _ _ _ _ _ valid.1 _ hdom
      (hrel step.constraint))

theorem false_of_trace [DecidableEq V] [DecidableEq P] {C : Type*}
    (edges : C → Fin 3 → V) (relation : C → (Fin 3 → P) → Prop)
    (domain : V → Finset P) (steps : List (Step C P))
    (valid : ValidTrace edges relation domain steps) (conflict : C)
    (empty : ¬∃ localAssignment, Compatible (run edges domain steps)
      (edges conflict) (relation conflict) localAssignment)
    (assignment : V → P) (hdom : Realizes domain assignment)
    (hrel : ∀ c, relation c (fun j ↦ assignment (edges c j))) : False :=
  false_of_no_compatible _ _ _ empty assignment
    (realizes_run edges relation domain steps valid assignment hdom hrel) (hrel conflict)

#print axioms realizes_erasePhase
#print axioms false_of_trace

end JSP000404Research.PhaseDomainPropagation
