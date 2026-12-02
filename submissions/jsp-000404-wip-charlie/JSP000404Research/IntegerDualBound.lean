import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Integer dual bounds with explicit variable intervals

This is the arithmetic soundness lemma for conditional capacity certificates.
Every row inequality and every variable interval remains an explicit premise.
No geometric exclusion or original-problem capacity is asserted here.
-/

namespace JSP000404Research.IntegerDualBound

open scoped BigOperators

variable {V C : Type*}

def residual (constraints : Finset C) (a : C → V → ℤ) (w : C → ℤ)
    (unit : ℤ) (v : V) : ℤ := unit - ∑ c ∈ constraints, w c * a c v

def intervalCap (r lo hi : ℤ) : ℤ := if 0 ≤ r then r * hi else r * lo

theorem mul_le_intervalCap (r lo hi x : ℤ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    r * x ≤ intervalCap r lo hi := by
  unfold intervalCap
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hhi h
  · exact mul_le_mul_of_nonpos_left hlo (le_of_lt (lt_of_not_ge h))

theorem weighted_upper_bound (vars : Finset V) (constraints : Finset C)
    (a : C → V → ℤ) (b w : C → ℤ) (lo hi x : V → ℤ) (unit : ℤ)
    (hw : ∀ c ∈ constraints, 0 ≤ w c)
    (hrows : ∀ c ∈ constraints, (∑ v ∈ vars, a c v * x v) ≤ b c)
    (hlo : ∀ v ∈ vars, lo v ≤ x v)
    (hhi : ∀ v ∈ vars, x v ≤ hi v) :
    unit * (∑ v ∈ vars, x v) ≤
      (∑ c ∈ constraints, w c * b c) +
        ∑ v ∈ vars, intervalCap (residual constraints a w unit v) (lo v) (hi v) := by
  have hr : (∑ c ∈ constraints, w c * (∑ v ∈ vars, a c v * x v)) ≤
      ∑ c ∈ constraints, w c * b c := by
    exact Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (hrows c hc) (hw c hc)
  have hv : (∑ v ∈ vars, residual constraints a w unit v * x v) ≤
      ∑ v ∈ vars, intervalCap (residual constraints a w unit v) (lo v) (hi v) := by
    exact Finset.sum_le_sum fun v hv ↦ mul_le_intervalCap _ _ _ _ (hlo v hv) (hhi v hv)
  have hid : unit * (∑ v ∈ vars, x v) =
      (∑ c ∈ constraints, w c * (∑ v ∈ vars, a c v * x v)) +
        ∑ v ∈ vars, residual constraints a w unit v * x v := by
    simp only [residual, Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := constraints) (t := vars)]
    simp_rw [mul_assoc]
    ring
  rw [hid]
  exact add_le_add hr hv

#print axioms weighted_upper_bound

end JSP000404Research.IntegerDualBound
