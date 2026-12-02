import JSP000404Research.ThirteenPhaseCoherence

/-!
# Projected-pair certificates for two through five rows

Every third row restricts the phase of a fixed pair. If the intersection of these
restrictions is empty, no coherent family can contain all the certificate rows.
-/

namespace JSP000404Research.ThirteenPhase.Projected

def sharedPhases (a b : Fin 520) : Finset (Fin 13) :=
  Finset.univ.filter fun t ↦ Shared (row a) (row b) t

def projectedPhases (a b c : Fin 520) : Finset (Fin 13) :=
  (sharedPhases a b).filter fun ab ↦
    ∃ ac ∈ sharedPhases a c, ∃ bc ∈ sharedPhases b c,
      OrderedPhases ab.val ac.val bc.val
        (before (row a) ab) (before (row a) ac) (before (row b) bc)

def allowed (a b : Fin 520) : List (Fin 520) → Finset (Fin 13)
  | [] => sharedPhases a b
  | c :: rest => projectedPhases a b c ∩ allowed a b rest

structure Certificate where
  rows : List (Fin 520)
  left : Fin 520
  right : Fin 520
  deriving DecidableEq

def Certificate.others (certificate : Certificate) : List (Fin 520) :=
  certificate.rows.filter fun c ↦ decide (c ≠ certificate.left ∧ c ≠ certificate.right)

def Certificate.Valid (certificate : Certificate) : Prop :=
  certificate.left ∈ certificate.rows ∧ certificate.right ∈ certificate.rows ∧
    certificate.left ≠ certificate.right ∧
    allowed certificate.left certificate.right certificate.others = ∅

instance (certificate : Certificate) : Decidable certificate.Valid :=
  inferInstanceAs (Decidable
    (certificate.left ∈ certificate.rows ∧ certificate.right ∈ certificate.rows ∧
      certificate.left ≠ certificate.right ∧
      allowed certificate.left certificate.right certificate.others = ∅))

theorem mem_allowed (a b : Fin 520) (t : Fin 13) (others : List (Fin 520)) :
    t ∈ sharedPhases a b ∧ (∀ c ∈ others, t ∈ projectedPhases a b c) →
      t ∈ allowed a b others := by
  induction others with
  | nil => exact fun h ↦ h.1
  | cons c rest ih =>
    rintro ⟨hshared, hprojected⟩
    exact Finset.mem_inter.mpr ⟨hprojected c (by simp),
      ih ⟨hshared, fun d hd ↦ hprojected d (by simp [hd])⟩⟩

theorem certificate_not_coherent {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (certificate : Certificate) (valid : certificate.Valid)
    (hvertices : ∀ r ∈ certificate.rows, ∃ v, codes v = r) : False := by
  rcases valid with ⟨hl, hr, hneq, hempty⟩
  obtain ⟨v, hv⟩ := hvertices _ hl
  obtain ⟨w, hw⟩ := hvertices _ hr
  have hvw : v ≠ w := by
    intro heq
    apply hneq
    rw [← hv, ← hw, heq]
  have hab : phase v w ∈ sharedPhases certificate.left certificate.right := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [hv, hw] using hshared v w hvw
  have hmem := mem_allowed certificate.left certificate.right (phase v w) certificate.others
  have hallowed : phase v w ∈ allowed certificate.left certificate.right certificate.others := by
    apply hmem
    refine ⟨hab, ?_⟩
    intro c hc
    obtain ⟨hcrows, hdistinct⟩ := List.mem_filter.mp hc
    have hdistinct := of_decide_eq_true hdistinct
    obtain ⟨z, hz⟩ := hvertices c hcrows
    have hvz : v ≠ z := by
      intro heq
      apply hdistinct.1
      rw [← hz, ← hv, heq]
    have hwz : w ≠ z := by
      intro heq
      apply hdistinct.2
      rw [← hz, ← hw, heq]
    apply Finset.mem_filter.mpr
    refine ⟨hab, phase v z, ?_, phase w z, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [hv, hz] using hshared v z hvz
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [hw, hz] using hshared w z hwz
    · simpa only [hv, hw, hz] using hcoherent v w z hvw hvz hwz
  rw [hempty] at hallowed
  exact Finset.notMem_empty _ hallowed

#print axioms certificate_not_coherent

end JSP000404Research.ThirteenPhase.Projected
