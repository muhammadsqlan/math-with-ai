import Bernstein1109
import Mathlib.Tactic.FieldSimp

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def prim (p : ℚ[X]) : ℚ[X] :=
  p.sum fun n a => monomial (n+1) (a/((n:ℚ)+1))

theorem derivative_prim (p : ℚ[X]) : derivative (prim p) = p := by
  unfold prim
  simp only [Polynomial.sum,derivative_sum,derivative_monomial_succ]
  conv_rhs => rw [← Polynomial.sum_monomial_eq p, Polynomial.sum]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact div_mul_cancel₀ _ (by positivity)

theorem prim_zero (p : ℚ[X]) : (prim p).eval 0 = 0 := by
  unfold prim Polynomial.sum
  rw [eval_finset_sum]
  simp [eval_monomial]

theorem primitive_unique {p q : ℚ[X]} (hd : derivative p = derivative q) (h₀ : p.eval 0=q.eval 0) :
    p=q := by
  have h : derivative (p-q)=0 := by rw [derivative_sub,hd,sub_self]
  have hc := eq_C_of_derivative_eq_zero h
  have hh := congrArg (fun r : ℚ[X] => r.eval 0) hc
  simp only [eval_sub,eval_C,h₀,sub_self] at hh
  have hh := hh.symm
  rw [hh,map_zero] at hc
  exact sub_eq_zero.mp hc

theorem prim_add (p q : ℚ[X]) : prim (p+q)=prim p+prim q := by
  apply primitive_unique
  · simp [derivative_prim]
  · simp [prim_zero]

theorem prim_C_mul (c : ℚ) (p : ℚ[X]) : prim (C c*p)=C c*prim p := by
  apply primitive_unique
  · simp [derivative_prim]
  · simp [prim_zero]

noncomputable def total (p : ℚ[X]) : ℚ := (prim p).eval 1
noncomputable def tailPrim (p : ℚ[X]) : ℚ[X] := C (total p)-prim p

theorem tail_at_one (p : ℚ[X]) : (tailPrim p).eval 1 = 0 := by simp [tailPrim,total]
theorem derivative_tail (p : ℚ[X]) : derivative (tailPrim p) = -p := by simp [tailPrim,derivative_prim]

theorem total_add (p q : ℚ[X]) : total (p+q)=total p+total q := by simp [total,prim_add]
theorem total_C_mul (c : ℚ) (p : ℚ[X]) : total (C c*p)=c*total p := by simp [total,prim_C_mul]

theorem total_derivative (p : ℚ[X]) : total (derivative p)=p.eval 1-p.eval 0 := by
  have hh : prim (derivative p) = p-C (p.eval 0) := by
    apply primitive_unique
    · simp [derivative_prim]
    · simp [prim_zero]
  simp [total,hh]

theorem prim_tail_adjoint (p q : ℚ[X]) :
    total (prim p*q) = total (p*tailPrim q) := by
  have h := total_derivative (prim p*tailPrim q)
  rw [derivative_mul,derivative_prim,derivative_tail] at h
  simp only [mul_neg,←sub_eq_add_neg,eval_mul,prim_zero,tail_at_one,mul_zero,zero_mul,sub_self] at h
  rw [sub_eq_add_neg,←show C (-1:ℚ)* (prim p*q) = -(prim p*q) by simp,
    total_add,total_C_mul] at h
  linarith

noncomputable def forward (m : ℚ) (e : Bool) (p : ℚ[X]) : ℚ[X] :=
  if e then X*p+C m*prim p else (1-X)*p+C m*tailPrim p
noncomputable def backward (m : ℚ) (e : Bool) (p : ℚ[X]) : ℚ[X] :=
  if e then X*p+C m*tailPrim p else (1-X)*p+C m*prim p

theorem transfer_adjoint (m : ℚ) (e : Bool) (p q : ℚ[X]) :
    total (forward m e p*q)=total (p*backward m e q) := by
  cases e
  · simp only [forward,backward,Bool.false_eq_true,if_false,ite_false,add_mul,mul_add,total_add]
    have h := prim_tail_adjoint q p
    rw [mul_comm (prim q) p,mul_comm q (tailPrim p)] at h
    congr 1
    · congr 1; ring
    · rw [mul_assoc,show p*(C m*prim q)=C m*(p*prim q) by ring,
          total_C_mul,total_C_mul,h]
  · simp only [forward,backward,if_pos rfl,ite_true,add_mul,mul_add,total_add]
    have h := prim_tail_adjoint p q
    congr 1
    · congr 1; ring
    · rw [mul_assoc,show p*(C m*tailPrim q)=C m*(p*tailPrim q) by ring,
          total_C_mul,total_C_mul,h]

noncomputable def forwardWord (m : ℚ) : List Bool → ℚ[X] → ℚ[X]
  | [],p => p
  | e::es,p => forward m e (forwardWord m es p)

noncomputable def backwardWord (m : ℚ) : List Bool → ℚ[X] → ℚ[X]
  | [],q => q
  | e::es,q => backwardWord m es (backward m e q)

theorem word_adjoint (m : ℚ) (es : List Bool) (p q : ℚ[X]) :
    total (forwardWord m es p*q)=total (p*backwardWord m es q) := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    change total (forward m e (forwardWord m es p)*q) =
      total (p*backwardWord m es (backward m e q))
    rw [transfer_adjoint,ih]

theorem tail_unique {p q : ℚ[X]} (hd : derivative p=derivative q) (h₁ : p.eval 1=q.eval 1) :
    p=q := by
  have h : derivative (p-q)=0 := by rw [derivative_sub,hd,sub_self]
  have hc := eq_C_of_derivative_eq_zero h
  have hh := congrArg (fun r : ℚ[X] => r.eval 1) hc
  simp only [eval_sub,eval_C,h₁,sub_self] at hh
  rw [← hh,map_zero] at hc
  exact sub_eq_zero.mp hc

theorem backward_positive_basis (m j : ℕ) (hj : j≤m) :
    backward ((m:ℚ)+1) true (B m j) = prefixB m j := by
  have he : (m:ℚ)+1≠0 := by positivity
  have h : C ((m:ℚ)+1)*tailPrim (B m j)=prefixB (m+1) j := by
    apply tail_unique
    · rw [derivative_C_mul,derivative_tail,derivative_prefixB]
      simp <;> ring
    · simp [tail_at_one,prefixB_at_one m j hj]
  simp only [backward,if_pos rfl,h]
  exact bernstein_positive_transfer m j

theorem beta_total (m j : ℕ) (hj : j≤m) :
    total (B m j)=((m:ℚ)+1)⁻¹ := by
  obtain ⟨P,hd,h₁,h₀⟩ := beta_polynomial_primitive m j hj
  have he : P=tailPrim (B m j) := tail_unique (hd.trans (derivative_tail _).symm)
    (h₁.trans (tail_at_one _).symm)
  rw [he] at h₀
  simpa [tailPrim,prim_zero] using h₀

#print axioms word_adjoint
#print axioms backward_positive_basis
#print axioms beta_total
end Fence1109
