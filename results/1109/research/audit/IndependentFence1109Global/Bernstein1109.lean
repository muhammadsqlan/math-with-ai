import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable abbrev B (n k : ℕ) := bernsteinPolynomial ℚ n k

noncomputable def prefixB (n j : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (j+1), B n k

/-- Polynomial tail primitive for a Bernstein term. -/
theorem derivative_prefixB (m j : ℕ) :
    derivative (prefixB (m+1) j) = -(m+1 : ℚ[X]) * B m j := by
  induction j with
  | zero =>
    simp [prefixB, bernsteinPolynomial.derivative_zero]
  | succ j ih =>
    rw [show prefixB (m+1) (j+1) = prefixB (m+1) j + B (m+1) (j+1) by
      exact Finset.sum_range_succ _ _, derivative_add, ih,
      bernsteinPolynomial.derivative_succ_aux]
    ring

theorem prefixB_at_one (m j : ℕ) (hj : j≤m) : (prefixB (m+1) j).eval 1 = 0 := by
  unfold prefixB
  rw [eval_finset_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hm : k≠m+1 := by have := Finset.mem_range.mp hk; omega
  simp [bernsteinPolynomial.eval_at_1,hm]

theorem prefixB_at_zero (m j : ℕ) : (prefixB m j).eval 0 = 1 := by
  unfold prefixB
  rw [eval_finset_sum]
  simp [bernsteinPolynomial.eval_at_0,Finset.sum_ite_eq',Finset.mem_range]

private theorem B_pascal (m j : ℕ) :
    B (m+1) (j+1) = (1-X)*B m (j+1) + X*B m j := by
  by_cases h : j<m
  · have h₁ : m+1-(j+1)=m-j := by omega
    have h₂ : m-j = (m-(j+1))+1 := by omega
    simp only [bernsteinPolynomial,h₁,Nat.choose_succ_succ,Nat.cast_add]
    rw [show (X:ℚ[X])^(j+1)=X^j*X by rw [pow_succ]]
    -- Only the left part has exponent m-j; expand it on the first term.
    rw [show (1-X : ℚ[X]) ^ (m-j) =
        (1-X) ^ (m-(j+1))*(1-X) by rw [←pow_succ,←h₂]]
    ring
  · by_cases he : j=m
    · subst j
      simp [bernsteinPolynomial,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),pow_succ,mul_comm]
    · have hm : m<j := by omega
      unfold B
      rw [bernsteinPolynomial.eq_zero_of_lt ℚ (by omega : m+1<j+1),
        bernsteinPolynomial.eq_zero_of_lt ℚ (by omega : m<j+1),
        bernsteinPolynomial.eq_zero_of_lt ℚ hm]
      ring

/-- The all-degree positive-direction Bernstein transfer identity
    underlying Huang's weak-map evaluation. The scaled primitive term
    is represented by the exact polynomial prefix, not integration code. -/
theorem bernstein_positive_transfer (m j : ℕ) :
    X*B m j + prefixB (m+1) j = prefixB m j := by
  induction j with
  | zero =>
    simp [prefixB,bernsteinPolynomial,pow_succ]
    ring
  | succ j ih =>
    rw [show prefixB (m+1) (j+1) = prefixB (m+1) j + B (m+1) (j+1) by
      exact Finset.sum_range_succ _ _,
      show prefixB m (j+1) = prefixB m j + B m (j+1) by
        exact Finset.sum_range_succ _ _, B_pascal, ←ih]
    ring

#print axioms derivative_prefixB
#print axioms prefixB_at_one
#print axioms prefixB_at_zero
#print axioms bernstein_positive_transfer

/-- Negative-direction transfer, obtained by the actual reflection x↦1-x.
The prefixes on the right are reflected to the terminal Bernstein sums. -/
theorem bernstein_negative_transfer (m j : ℕ) (hj : j≤m) :
    (1-X)*B m (m-j)+(prefixB (m+1) j).comp (1-X) =
      (prefixB m j).comp (1-X) := by
  have he := congrArg (fun p : ℚ[X] => p.comp (1-X)) (bernstein_positive_transfer m j)
  simpa [add_comp,mul_comp,X_comp,bernsteinPolynomial.flip ℚ m j hj] using he

#print axioms bernstein_negative_transfer

theorem beta_polynomial_primitive (m j : ℕ) (hj : j≤m) :
    ∃ P : ℚ[X], derivative P = -B m j ∧
      P.eval 1 = 0 ∧ P.eval 0 = ((m:ℚ)+1)⁻¹ := by
  have he : (m : ℚ)+1 ≠ 0 := by positivity
  let c := ((m:ℚ)+1)⁻¹
  let P := C c * prefixB (m+1) j
  have hc : (C c : ℚ[X]) * ((m:ℚ[X])+1) = 1 := by
    rw [show ((m:ℚ[X])+1) = C ((m:ℚ)+1) by simp,←map_mul]
    simp [c,he]
  refine ⟨P,?_,?_,?_⟩
  · unfold P
    rw [derivative_C_mul,derivative_prefixB]
    rw [show (C c : ℚ[X]) * (-((m:ℚ[X])+1)*B m j) =
        -((C c * ((m:ℚ[X])+1))*B m j) by ring, hc,one_mul]
  · simp [P,prefixB_at_one m j hj]
  · simp [P,prefixB_at_zero,c]

#print axioms beta_polynomial_primitive
end Fence1109
