import JSP000404Research.ThirteenPhasePropagationBounded
import JSP000404Research.ThirteenPhaseCoherence

/-! The checked six-row traces exclude those rows from every coherent row family. -/

namespace JSP000404Research.ThirteenPhase

private theorem positive_bit_of_row_true {i : Fin 520} {c : Fin 13}
    (h : row i c = some true) : (positiveMask i).testBit c.val = true := by
  unfold row at h
  split_ifs at h with hp hn <;> simp_all

private theorem negative_bit_of_row_false {i : Fin 520} {c : Fin 13}
    (h : row i c = some false) : (negativeMask i).testBit c.val = true := by
  unfold row at h
  split_ifs at h with hp hn <;> simp_all

private theorem shared_mask {i j : Fin 520} {c : Fin 13}
    (h : Shared (row i) (row j) c) :
    ((positiveMask i &&& negativeMask j) |||
      (negativeMask i &&& positiveMask j)).testBit c.val = true := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp [Nat.testBit_or, Nat.testBit_and,
      positive_bit_of_row_true hi, negative_bit_of_row_false hj]
  · simp [Nat.testBit_or, Nat.testBit_and,
      negative_bit_of_row_false hi, positive_bit_of_row_true hj]

private theorem pair_distinct : ∀ e : Fin 15,
    GACBounded.pairVertices e 0 ≠ GACBounded.pairVertices e 1 := by decide +kernel

private theorem triangle_distinct : ∀ t : Fin 20,
    GACBounded.triangleVertices t 0 ≠ GACBounded.triangleVertices t 1 ∧
    GACBounded.triangleVertices t 0 ≠ GACBounded.triangleVertices t 2 ∧
    GACBounded.triangleVertices t 1 ≠ GACBounded.triangleVertices t 2 := by decide +kernel

private theorem triangle_pairs : ∀ t : Fin 20,
    GACBounded.pairVertices (GACBounded.triangleEdges t 0) =
      ![GACBounded.triangleVertices t 0, GACBounded.triangleVertices t 1] ∧
    GACBounded.pairVertices (GACBounded.triangleEdges t 1) =
      ![GACBounded.triangleVertices t 0, GACBounded.triangleVertices t 2] ∧
    GACBounded.pairVertices (GACBounded.triangleEdges t 2) =
      ![GACBounded.triangleVertices t 1, GACBounded.triangleVertices t 2] := by decide +kernel

set_option maxRecDepth 32768 in
private theorem six_code_injective : ∀ i : Fin 52,
    Function.Injective (GACBounded.code i) := by decide +kernel

theorem six_core_not_coherent {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (i : Fin 52) (vertex : Fin 6 → V)
    (hcode : ∀ j, codes (vertex j) = GACBounded.code i j) : False := by
  have hinj : Function.Injective vertex := by
    intro a b hab
    apply six_code_injective i
    rw [← hcode a, ← hcode b, hab]
  let assignment (e : Fin 15) : Fin 13 :=
    phase (vertex (GACBounded.pairVertices e 0)) (vertex (GACBounded.pairVertices e 1))
  apply GACBounded.core_impossible i assignment
  · intro e
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs := hshared _ _ (hinj.ne (pair_distinct e))
    rw [hcode, hcode] at hs
    exact shared_mask hs
  · intro t
    have hd := triangle_distinct t
    have hc := hcoherent
      (vertex (GACBounded.triangleVertices t 0))
      (vertex (GACBounded.triangleVertices t 1))
      (vertex (GACBounded.triangleVertices t 2))
      (hinj.ne hd.1) (hinj.ne hd.2.1) (hinj.ne hd.2.2)
    simp only [hcode] at hc
    simpa only [GACBounded.triangleRelation, assignment,
      (triangle_pairs t).1, (triangle_pairs t).2.1, (triangle_pairs t).2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, GACBounded.before, before,
      ElevenPhase.OrderedPhases, OrderedPhases, ElevenPhase.Between, Between] using hc

def sixCoreRows (i : Fin 52) : List (Fin 520) := List.ofFn (GACBounded.code i)

theorem six_core_rows_not_coherent {V : Type*} (codes : V → Fin 520)
    (phase : V → V → Fin 13)
    (hshared : ∀ v w, v ≠ w → Shared (row (codes v)) (row (codes w)) (phase v w))
    (hcoherent : Coherent (fun v ↦ row (codes v)) phase)
    (i : Fin 52) (hvertices : ∀ r ∈ sixCoreRows i, ∃ v, codes v = r) : False := by
  classical
  have hex (j : Fin 6) : ∃ v, codes v = GACBounded.code i j :=
    hvertices _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  exact six_core_not_coherent codes phase hshared hcoherent i
    (fun j ↦ (hex j).choose) (fun j ↦ (hex j).choose_spec)

#print axioms six_core_rows_not_coherent

end JSP000404Research.ThirteenPhase
