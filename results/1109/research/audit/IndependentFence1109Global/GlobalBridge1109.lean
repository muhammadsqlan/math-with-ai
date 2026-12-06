import ForwardBasis1109
import PermutationCount1109

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def evaluateR (t : ℚ) : ℤ[X] →+* ℚ :=
  eval₂RingHom (Int.castRingHom ℚ) t

theorem eval_multiplier (t : ℚ) (d : Option ℤ) :
    evaluateR t (multiplier d)=rate t d := by
  cases d with
  | none => simp [evaluateR,multiplier,rate]
  | some d =>
    change eval₂ (Int.castRingHom ℚ) t (X+C d) = t+(d:ℚ)
    rw [eval₂_add,eval₂_X,eval₂_C]
    rfl

theorem forward_add (t : ℚ) (e : Bool) (p q : ℚ[X]) :
    forward t e (p+q)=forward t e p+forward t e q := by
  cases e <;> simp [forward,tail_add,prim_add] <;> ring

theorem forward_C_mul (t c : ℚ) (e : Bool) (p : ℚ[X]) :
    forward t e (C c*p)=C c*forward t e p := by
  cases e <;> simp [forward,tail_C_mul,prim_C_mul] <;> ring

theorem forward_zero (t : ℚ) (e : Bool) : forward t e 0=0 := by
  have h := forward_add t e 0 0
  simp only [add_zero] at h
  exact left_eq_add.mp h

theorem forward_sum {α : Type} (t : ℚ) (e : Bool) (s : Finset α) (f : α → ℚ[X]) :
    forward t e (∑ x∈s,f x) = ∑ x∈s,forward t e (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forward_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, forward_add,ih]

theorem forwardWord_C_mul (t c : ℚ) (es : List Bool) (p : ℚ[X]) :
    forwardWord t es (C c*p)=C c*forwardWord t es p := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [forwardWord,ih,forward_C_mul]

noncomputable def endpointEval (t : ℚ) (es : List Bool) (h : Fin (es.length+1)) : ℚ :=
  evaluateR t (rowPoly (histories es h))

theorem endpointEval_step (t : ℚ) (e : Bool) (es : List Bool) (j : Fin ((e::es).length+1)) :
    endpointEval t (e::es) j =
      ∑ h : Fin (es.length+1), rate t (edgeFactor e (es.length+1) h.val j.val)*endpointEval t es h := by
  change evaluateR t (rowPoly (transition e (histories es) j)) = _
  rw [actual_recurrence,map_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [map_mul,eval_multiplier]
  rfl

noncomputable def densityRaw (t : ℚ) (es : List Bool) : ℚ[X] :=
  ∑ h : Fin (es.length+1), C (endpointEval t es h)*B es.length h.val

theorem density_raw_exact (t : ℚ) (es : List Bool) :
    C (es.length.factorial : ℚ)*forwardWord t es (C t) = densityRaw t es := by
  induction es with
  | nil =>
    have he : ∀ h : Fin 1, h.val=0 := fun h => by have := h.isLt; omega
    simp [densityRaw,endpointEval,evaluateR,forwardWord,histories,rowPoly,listPoly,he,bernsteinPolynomial]
  | cons e es ih =>
    let n := es.length
    have hn : (n:ℚ)+1≠0 := by positivity
    have hInv : (C ((n:ℚ)+1):ℚ[X])*C (((n:ℚ)+1)⁻¹)=1 := by
      rw [←map_mul,mul_inv_cancel₀ hn,map_one]
    change C ((n+1).factorial : ℚ)*forward t e (forwardWord t es (C t)) = _
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,map_mul,mul_assoc,←forward_C_mul,ih]
    unfold densityRaw
    rw [forward_sum,Finset.mul_sum]
    have hb (h : Fin (n+1)) : forward t e (B n h.val) =
        C (((n:ℚ)+1)⁻¹)*∑ j : Fin (n+2), C (rate t (edgeFactor e (n+1) h.val j.val))*B (n+1) j.val := by
      rw [forward_basis _ _ _ _ (by omega)]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun j => C (rate t (edgeFactor e (n+1) h.val j))*B (n+1) j) _).symm
    change (∑ h : Fin (n+1), C ((n:ℚ)+1)*forward t e (C (endpointEval t es h)*B n h.val)) =
      ∑ j : Fin (n+2), C (endpointEval t (e::es) j)*B (n+1) j.val
    simp_rw [forward_C_mul,hb]
    have hs (h : Fin (n+1)) :
        C ((n:ℚ)+1)*(C (endpointEval t es h)*
          (C (((n:ℚ)+1)⁻¹)*∑ j : Fin (n+2), C (rate t (edgeFactor e (n+1) h.val j.val))*B (n+1) j.val)) =
        C (endpointEval t es h)*∑ j : Fin (n+2), C (rate t (edgeFactor e (n+1) h.val j.val))*B (n+1) j.val := by
      calc
        _ = (C ((n:ℚ)+1)*C (((n:ℚ)+1)⁻¹))*
          (C (endpointEval t es h)*∑ j : Fin (n+2), C (rate t (edgeFactor e (n+1) h.val j.val))*B (n+1) j.val) := by ring
        _ = _ := by rw [hInv,one_mul]
    simp_rw [hs,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [endpointEval_step,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    rw [map_mul]
    ring

theorem density_total (t : ℚ) (es : List Bool) :
    ((es.length+1).factorial : ℚ) * total (forwardWord t es (C t)) =
      evaluateR t (fenceRecPoly es) := by
  have h := congrArg total (density_raw_exact t es)
  rw [total_C_mul] at h
  unfold densityRaw at h
  rw [total_sum] at h
  simp_rw [total_C_mul] at h
  have hBeta (h : Fin (es.length+1)) :
      total (B es.length h.val) = ((es.length:ℚ)+1)⁻¹ := beta_total _ _ (by omega)
  simp_rw [hBeta] at h
  rw [←Finset.sum_mul] at h
  have hn : (es.length:ℚ)+1≠0 := by positivity
  unfold fenceRecPoly
  rw [row_flatten,map_sum]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,h]
  rw [mul_comm ((es.length:ℚ)+1),mul_assoc,inv_mul_cancel₀ hn,mul_one]
  rfl

theorem exact_weak_evaluation_rational (m : ℕ) (es : List Bool) :
    evaluateR ((m:ℚ)+1) (fenceRecPoly es) =
      ((es.length+1).factorial * weakCount es (m+1) : ℕ) := by
  rw [← density_total]
  have hC : (C ((m:ℚ)+1):ℚ[X]) = C ((m:ℚ)+1)*1 := by simp
  rw [hC,forwardWord_C_mul,total_C_mul,iterated_transfer_literal_weak_maps]
  have hm : (m:ℚ)+1≠0 := by positivity
  push_cast
  field_simp

theorem exact_weak_evaluation (es : List Bool) :
    NormalizedOrder es (fenceRecPoly es) := by
  intro m hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  apply (Int.cast_injective (α := ℚ))
  have he := exact_weak_evaluation_rational b es
  have hc : ((b:ℚ)+1) = ((((b+1:ℕ):ℤ)):ℚ) := by norm_cast
  rw [hc] at he
  change eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) ((b+1:ℕ):ℤ)) (fenceRecPoly es) = _ at he
  rw [eval₂_at_apply] at he
  simpa using he

theorem literal_weak_map_ratio (es : List Bool) (p : ℤ[X]) (i : ℕ)
    (hp : NormalizedOrder es p) :
    p.coeff i*stirling (es.length+1) (i+1) ≤
      p.coeff (i+1)*stirling (es.length+1) i := by
  rw [order_unique hp (exact_weak_evaluation es)]
  exact fenceRec_stirling_ratio es i

theorem literal_greedy_weak_evaluation (es : List Bool) :
    NormalizedOrder es (greedyPolynomial es) := by
  rw [exact_permutation_polynomial]
  exact exact_weak_evaluation es

#print axioms literal_greedy_weak_evaluation
#print axioms density_raw_exact
#print axioms exact_weak_evaluation
#print axioms literal_weak_map_ratio

end Fence1109
