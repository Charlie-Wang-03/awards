import JSP000404Research.FifteenPhaseOrder
import JSP000404Research.FifteenPhaseData

/-! Actual shared phases and triple coherence, before any capacity assertion. -/

namespace JSP000404Research.FifteenPhase

def before (r : Fin 15 → Option Bool) (phase : Fin 15) : Bool :=
  r phase == some (decide ((phase.val : ℤ) % 2 = 0))

def Shared (r s : Fin 15 → Option Bool) (phase : Fin 15) : Prop :=
  (r phase = some true ∧ s phase = some false) ∨
    (r phase = some false ∧ s phase = some true)

instance (r s : Fin 15 → Option Bool) (phase : Fin 15) : Decidable (Shared r s phase) :=
  inferInstanceAs (Decidable
    ((r phase = some true ∧ s phase = some false) ∨
      (r phase = some false ∧ s phase = some true)))

def Coherent {V : Type*} (r : V → Fin 15 → Option Bool) (phase : V → V → Fin 15) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    OrderedPhases (phase a b).val (phase a c).val (phase b c).val
      (before (r a) (phase a b)) (before (r a) (phase a c)) (before (r b) (phase b c))


end JSP000404Research.FifteenPhase
