import JSP000404Research.ThirteenPhaseOrder
import JSP000404Research.ThirteenPhaseData

/-! Actual shared phases and triple coherence, before any capacity assertion. -/

namespace JSP000404Research.ThirteenPhase

def before (r : Fin 13 → Option Bool) (phase : Fin 13) : Bool :=
  r phase == some (decide ((phase.val : ℤ) % 2 = 0))

def Shared (r s : Fin 13 → Option Bool) (phase : Fin 13) : Prop :=
  (r phase = some true ∧ s phase = some false) ∨
    (r phase = some false ∧ s phase = some true)

instance (r s : Fin 13 → Option Bool) (phase : Fin 13) : Decidable (Shared r s phase) :=
  inferInstanceAs (Decidable
    ((r phase = some true ∧ s phase = some false) ∨
      (r phase = some false ∧ s phase = some true)))

def Coherent {V : Type*} (r : V → Fin 13 → Option Bool) (phase : V → V → Fin 13) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    OrderedPhases (phase a b).val (phase a c).val (phase b c).val
      (before (r a) (phase a b)) (before (r a) (phase a c)) (before (r b) (phase b c))


end JSP000404Research.ThirteenPhase
