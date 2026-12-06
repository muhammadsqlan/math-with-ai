import WeakSymmetry1109

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def rate (t : ℚ) : Option ℤ → ℚ
  | none => 0
  | some d => t+(d:ℚ)

theorem prefixB_sum (n j : ℕ) (hj : j≤n) :
    prefixB n j = ∑ k ∈ Finset.range (n+1), if k≤j then B n k else 0 := by
  unfold prefixB
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem band_complement (n j : ℕ) (hj : j≤n) :
    (1:ℚ[X])-prefixB n j = band true n (j+1) := by
  rw [sub_eq_iff_eq_add]
  rw [prefixB_sum n j hj]
  unfold band
  rw [←Finset.sum_add_distrib]
  trans ∑ k∈Finset.range (n+1), B n k
  · exact (bernsteinPolynomial.sum ℚ n).symm
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k≤j
    · simp [good,h,show ¬j+1≤k by omega]
    · simp [good,h,show j+1≤k by omega]

theorem tail_basis (n h : ℕ) (hh : h≤n) :
    tailPrim (B n h)=C (((n:ℚ)+1)⁻¹)*prefixB (n+1) h := by
  have he : (n:ℚ)+1≠0 := by positivity
  apply tail_unique
  · rw [derivative_tail,derivative_C_mul,derivative_prefixB]
    have hc : C (((n:ℚ)+1)⁻¹)*((n:ℚ[X])+1)=1 := by
      rw [show (n:ℚ[X])+1 = C ((n:ℚ)+1) by simp,←map_mul,inv_mul_cancel₀ he,map_one]
    calc
      _ = -((C (((n:ℚ)+1)⁻¹)*((n:ℚ[X])+1))*B n h) := by rw [hc,one_mul]
      _ = _ := by ring
  · simp [tail_at_one,prefixB_at_one n h hh]

theorem prim_basis (n h : ℕ) (hh : h≤n) :
    prim (B n h)=C (((n:ℚ)+1)⁻¹)*band true (n+1) (h+1) := by
  have ht := tail_basis n h hh
  rw [tailPrim,beta_total n h hh] at ht
  rw [← band_complement (n+1) h (by omega),mul_sub,mul_one,←ht]
  ring

theorem X_basis (n h : ℕ) (hh : h≤n) :
    X*B n h = C (((n:ℚ)+1)⁻¹) * (C ((h:ℚ)+1)*B (n+1) (h+1)) := by
  have hc : ((n:ℚ[X])+1)*((n.choose h:ℕ):ℚ[X]) =
      ((h:ℚ[X])+1)*(((n+1).choose (h+1):ℕ):ℚ[X]) := by
    exact_mod_cast (Nat.succ_mul_choose_eq n h).trans (Nat.mul_comm _ _)
  have he : (n:ℚ)+1≠0 := by positivity
  have hv : (C (((n:ℚ)+1)⁻¹) : ℚ[X])*((n:ℚ[X])+1)=1 := by
    rw [show (n:ℚ[X])+1 = C ((n:ℚ)+1) by simp,←map_mul,inv_mul_cancel₀ he,map_one]
  unfold B
  simp only [bernsteinPolynomial,show n+1-(h+1)=n-h by omega,pow_succ,C_add,C_1,map_natCast]
  calc
    _ = (C (((n:ℚ)+1)⁻¹) : ℚ[X])*
        (((n:ℚ[X])+1) * (n.choose h:ℚ[X])) * X^h * X * (1-X)^(n-h) := by
      rw [←mul_assoc (C _) ((n:ℚ[X])+1),hv]; ring
    _ = _ := by rw [hc]; ring

theorem one_sub_X_basis (n h : ℕ) (hh : h≤n) :
    (1-X)*B n h = C (((n:ℚ)+1)⁻¹) * (C ((n+1-h:ℕ):ℚ)*B (n+1) h) := by
  have he := congrArg (fun p : ℚ[X] => p.comp (1-X)) (X_basis n (n-h) (by omega))
  simp only [mul_comp,X_comp,C_comp,bernsteinPolynomial.flip ℚ _ _ (by omega : n-h≤n),
    bernsteinPolynomial.flip ℚ _ _ (by omega : n-h+1≤n+1),show n-(n-h)=h by omega,
    show n+1-(n-h+1)=h by omega] at he
  have heq : ((n-h:ℕ):ℚ)+1 = ((n+1-h:ℕ):ℚ) := by
    exact_mod_cast (show n-h+1=n+1-h by omega)
  rwa [heq] at he

theorem forward_basis (t : ℚ) (e : Bool) (n h : ℕ) (hh : h≤n) :
    forward t e (B n h) =
      C (((n:ℚ)+1)⁻¹) *
        ∑ j∈Finset.range (n+2), C (rate t (edgeFactor e (n+1) h j))*B (n+1) j := by
  cases e
  · simp only [forward,Bool.false_eq_true,if_false,ite_false]
    rw [one_sub_X_basis _ _ hh,tail_basis _ _ hh]
    have hsum : (∑ j∈Finset.range (n+2), C (rate t (edgeFactor false (n+1) h j))*B (n+1) j) =
        C ((n+1-h:ℕ):ℚ)*B (n+1) h + C t*prefixB (n+1) h := by
      have hd : (∑ j∈Finset.range (n+2), if j=h then
          C ((n+1-h:ℕ):ℚ)*B (n+1) h else 0) = C ((n+1-h:ℕ):ℚ)*B (n+1) h := by
        rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
      rw [prefixB_sum _ _ (by omega),Finset.mul_sum,←hd,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h₁ : h=j
      · subst j
        simp [edgeFactor,rate,map_add,add_mul,add_comm]
      · by_cases h₂ : j<h
        · simp [edgeFactor,rate,h₁,h₂,Ne.symm h₁,le_of_lt h₂]
        · simp [edgeFactor,rate,h₁,h₂,Ne.symm h₁,show ¬j≤h by omega]
    rw [hsum]
    ring
  · simp only [forward,if_pos rfl,ite_true]
    rw [X_basis _ _ hh,prim_basis _ _ hh]
    have hsum : (∑ j∈Finset.range (n+2), C (rate t (edgeFactor true (n+1) h j))*B (n+1) j) =
        C ((h:ℚ)+1)*B (n+1) (h+1) + C t*band true (n+1) (h+1) := by
      unfold band
      have hd : (∑ j∈Finset.range (n+2), if j=h+1 then
          C ((h:ℚ)+1)*B (n+1) (h+1) else 0) = C ((h:ℚ)+1)*B (n+1) (h+1) := by
        rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
      rw [Finset.mul_sum,←hd,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h₁ : h+1=j
      · subst j
        simp [good,edgeFactor,rate,map_add,add_mul,add_comm]
      · by_cases h₂ : h+1<j
        · simp [good,edgeFactor,rate,h₁,h₂,Ne.symm h₁,le_of_lt h₂]
        · simp [good,edgeFactor,rate,h₁,h₂,Ne.symm h₁,show ¬h+1≤j by omega]
    rw [hsum]
    ring

#print axioms forward_basis
end Fence1109
