import JSP000404Research.ElevenPhaseSequential

/-!
# A semantic valuation for a weighted missing-slot counter

Repeated input indices encode integer slot weights. All auxiliary variables are
interpreted by actual prefix counts; no satisfiability assumption is introduced.
-/

namespace JSP000404Research.WeightedMissing

open ElevenPhase

set_option maxRecDepth 4096

def inputBit {k n : ℕ} (hn : 0 < n) (input : Fin n → Fin k)
    (missing : Fin k → Bool) (i : ℕ) : Bool :=
  missing (input ⟨i % n, Nat.mod_lt _ hn⟩)

def valuation {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin 520 → Prop) (limit : ℕ) : Sat.Valuation := fun v ↦
  if v < 520 then selected ⟨v % 520, Nat.mod_lt _ (by decide)⟩
  else if v < 520 + k then missing ⟨(v - 520) % k, Nat.mod_lt _ hk⟩ = true
  else (v - (520 + k)) % (limit + 1) + 1 ≤
    prefixCount (inputBit hn input missing) ((v - (520 + k)) / (limit + 1) + 1)

theorem valuation_row {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin 520 → Prop) (limit : ℕ) (r : Fin 520) :
    valuation hk hn input missing selected limit r.val ↔ selected r := by
  simp [valuation, r.isLt, Nat.mod_eq_of_lt r.isLt]

theorem valuation_missing {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin 520 → Prop) (limit : ℕ) (s : Fin k) :
    valuation hk hn input missing selected limit (520 + s.val) ↔ missing s = true := by
  have hrow : ¬520 + s.val < 520 := by omega
  have hslot : 520 + s.val < 520 + k := by omega
  simp [valuation, hrow, hslot, Nat.mod_eq_of_lt s.isLt]

theorem valuation_counter {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin 520 → Prop) (limit i j : ℕ) (hj : j ≤ limit) :
    valuation hk hn input missing selected limit (520 + k + i * (limit + 1) + j) ↔
      j + 1 ≤ prefixCount (inputBit hn input missing) (i + 1) := by
  have hrow : ¬520 + k + i * (limit + 1) + j < 520 := by omega
  have hslot : ¬520 + k + i * (limit + 1) + j < 520 + k := by omega
  have hsub : 520 + k + i * (limit + 1) + j - (520 + k) = i * (limit + 1) + j := by omega
  have hdiv : (i * (limit + 1) + j) / (limit + 1) = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (i * (limit + 1) + j) % (limit + 1) = j :=
    Nat.mul_add_mod_of_lt (by omega)
  simp only [valuation, if_neg hrow, if_neg hslot, hsub, hdiv, hmod]

theorem counter_satisfied {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (input : Fin n → Fin k) (missing : Fin k → Bool)
    (selected : Fin 520 → Prop) (limit : ℕ)
    (hbound : prefixCount (inputBit hn input missing) n ≤ limit) :
    (valuation hk hn input missing selected limit).satisfies_fmla
      (sequentialClauses (fun i ↦ 520 + (input ⟨i % n, Nat.mod_lt _ hn⟩).val)
        (520 + k) n limit) := by
  apply sequentialClauses_satisfied _ (inputBit hn input missing) _ _ _ _ hn
  · intro i hi
    exact valuation_missing hk hn input missing selected limit _
  · intro i j hi hj
    exact valuation_counter hk hn input missing selected limit i j hj
  · exact hbound

#print axioms counter_satisfied

end JSP000404Research.WeightedMissing
