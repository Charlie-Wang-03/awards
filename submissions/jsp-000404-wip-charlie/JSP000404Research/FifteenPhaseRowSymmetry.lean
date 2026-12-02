import JSP000404Research.FifteenPhaseSymmetry
import JSP000404Research.FifteenPhaseCoherence

/-! Transport shared events and coherence through finite phase symmetries. -/

namespace JSP000404Research.FifteenPhase.Symmetry

def rotationEquiv : Fin 15 ≃ Fin 15 where
  toFun := rotate
  invFun := rotateBack
  left_inv := fun t ↦ (rotate_inverse t).1
  right_inv := fun t ↦ (rotate_inverse t).2

def reflectionEquiv : Fin 15 ≃ Fin 15 where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_inverse
  right_inv := reflect_inverse

def moveRow (σ : Fin 15 ≃ Fin 15) (r : Fin 15 → Option Bool) : Fin 15 → Option Bool :=
  fun t ↦ r (σ.symm t)

theorem shared_move (σ : Fin 15 ≃ Fin 15) {r s : Fin 15 → Option Bool} {t : Fin 15}
    (h : Shared r s t) : Shared (moveRow σ r) (moveRow σ s) (σ t) := by
  simpa only [Shared, moveRow, Equiv.symm_apply_apply] using h

private theorem retwist_bit : ∀ (t u : Fin 15) (b : Bool),
    (some b == some (decide ((u.val : ℤ) % 2 = 0))) =
      retwist t u (some b == some (decide ((t.val : ℤ) % 2 = 0))) := by
  decide +kernel

theorem before_move (σ : Fin 15 ≃ Fin 15) {r : Fin 15 → Option Bool}
    {t : Fin 15} {b : Bool} (h : r t = some b) :
    before (moveRow σ r) (σ t) = retwist t (σ t) (before r t) := by
  simpa only [before, moveRow, Equiv.symm_apply_apply, h] using retwist_bit t (σ t) b

theorem coherent_move {V : Type*} (σ : Fin 15 ≃ Fin 15)
    (horder : ∀ (a b c : Fin 15) (x y z : Bool),
      OrderedPhases a.val b.val c.val x y z ↔
        OrderedPhases (σ a).val (σ b).val (σ c).val
          (retwist a (σ a) x) (retwist b (σ b) y) (retwist c (σ c) z))
    (r : V → Fin 15 → Option Bool) (phase : V → V → Fin 15)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) :
    Coherent (fun v ↦ moveRow σ (r v)) (fun v w ↦ σ (phase v w)) := by
  have filled {v w : V} (hvw : v ≠ w) : ∃ b, r v (phase v w) = some b := by
    rcases hshared v w hvw with h | h
    · exact ⟨true, h.1⟩
    · exact ⟨false, h.1⟩
  intro v w z hvw hvz hwz
  obtain ⟨ab, hab⟩ := filled hvw
  obtain ⟨ac, hac⟩ := filled hvz
  obtain ⟨bc, hbc⟩ := filled hwz
  rw [before_move σ hab, before_move σ hac, before_move σ hbc]
  exact (horder _ _ _ _ _ _).mp (hcoherent v w z hvw hvz hwz)

theorem coherent_rotate {V : Type*} (r : V → Fin 15 → Option Bool)
    (phase : V → V → Fin 15)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) :
    Coherent (fun v ↦ moveRow rotationEquiv (r v)) (fun v w ↦ rotate (phase v w)) :=
  coherent_move rotationEquiv ordered_rotate r phase hshared hcoherent

theorem coherent_reflect {V : Type*} (r : V → Fin 15 → Option Bool)
    (phase : V → V → Fin 15)
    (hshared : ∀ v w, v ≠ w → Shared (r v) (r w) (phase v w))
    (hcoherent : Coherent r phase) :
    Coherent (fun v ↦ moveRow reflectionEquiv (r v)) (fun v w ↦ reflect (phase v w)) :=
  coherent_move reflectionEquiv ordered_reflect r phase hshared hcoherent

#print axioms coherent_rotate
#print axioms coherent_reflect

end JSP000404Research.FifteenPhase.Symmetry
