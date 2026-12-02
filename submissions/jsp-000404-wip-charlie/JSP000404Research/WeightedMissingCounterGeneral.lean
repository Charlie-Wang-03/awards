import JSP000404Research.ElevenPhaseSequential

/-!
# A weighted missing-slot counter with an arbitrary row count

Repeated input indices encode integer slot weights. All auxiliary variables are
interpreted by actual prefix counts; no satisfiability assumption is introduced.
-/

namespace JSP000404Research.WeightedMissingGeneral

open ElevenPhase

set_option maxRecDepth 4096

def inputBit {k n : ℕ} (hn : 0 < n) (input : Fin n → Fin k)
    (missing : Fin k → Bool) (i : ℕ) : Bool :=
  missing (input ⟨i % n, Nat.mod_lt _ hn⟩)

def valuation {rowCount k n : ℕ} (hrowCount : 0 < rowCount) (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin rowCount → Prop) (limit : ℕ) : Sat.Valuation := fun v ↦
  if v < rowCount then selected ⟨v % rowCount, Nat.mod_lt _ hrowCount⟩
  else if v < rowCount + k then missing ⟨(v - rowCount) % k, Nat.mod_lt _ hk⟩ = true
  else (v - (rowCount + k)) % (limit + 1) + 1 ≤
    prefixCount (inputBit hn input missing) ((v - (rowCount + k)) / (limit + 1) + 1)

theorem valuation_row {rowCount k n : ℕ} (hrowCount : 0 < rowCount) (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin rowCount → Prop) (limit : ℕ) (r : Fin rowCount) :
    valuation hrowCount hk hn input missing selected limit r.val ↔ selected r := by
  simp [valuation, r.isLt, Nat.mod_eq_of_lt r.isLt]

theorem valuation_missing {rowCount k n : ℕ} (hrowCount : 0 < rowCount) (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin rowCount → Prop) (limit : ℕ) (s : Fin k) :
    valuation hrowCount hk hn input missing selected limit (rowCount + s.val) ↔
      missing s = true := by
  have hrow : ¬rowCount + s.val < rowCount := by omega
  have hslot : rowCount + s.val < rowCount + k := by omega
  simp [valuation, hrow, hslot, Nat.mod_eq_of_lt s.isLt]

theorem valuation_counter {rowCount k n : ℕ} (hrowCount : 0 < rowCount) (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin rowCount → Prop) (limit i j : ℕ) (hj : j ≤ limit) :
    valuation hrowCount hk hn input missing selected limit (rowCount + k + i * (limit + 1) + j) ↔
      j + 1 ≤ prefixCount (inputBit hn input missing) (i + 1) := by
  have hrow : ¬rowCount + k + i * (limit + 1) + j < rowCount := by omega
  have hslot : ¬rowCount + k + i * (limit + 1) + j < rowCount + k := by omega
  have hsub : rowCount + k + i * (limit + 1) + j - (rowCount + k) = i * (limit + 1) + j := by omega
  have hdiv : (i * (limit + 1) + j) / (limit + 1) = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (i * (limit + 1) + j) % (limit + 1) = j :=
    Nat.mul_add_mod_of_lt (by omega)
  simp only [valuation, ite_eq_right hrow, ite_eq_right hslot, hsub, hdiv, hmod]

theorem counter_satisfied {rowCount k n : ℕ} (hrowCount : 0 < rowCount) (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin rowCount → Prop) (limit : ℕ)
    (hbound : prefixCount (inputBit hn input missing) n ≤ limit) :
    (valuation hrowCount hk hn input missing selected limit).satisfies_fmla
      (sequentialClauses (fun i ↦ rowCount + (input ⟨i % n, Nat.mod_lt _ hn⟩).val)
        (rowCount + k) n limit) := by
  apply sequentialClauses_satisfied _ (inputBit hn input missing) _ _ _ _ hn
  · intro i hi
    exact valuation_missing hrowCount hk hn input missing selected limit _
  · intro i j hi hj
    exact valuation_counter hrowCount hk hn input missing selected limit i j hj
  · exact hbound

#print axioms counter_satisfied

end JSP000404Research.WeightedMissingGeneral
