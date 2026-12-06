import PermutationBridge1109
import Mathlib.Data.Fintype.Perm
import WeakMaps1109

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def endpointGreedy (es : List Bool) (h : Fin (es.length+1)) : ℤ[X] :=
    ∑ a : Equiv.Perm (Fin (es.length+1)),
      if (greedyScan es a).1=h then X^((greedyScan es a).2) else 0

noncomputable def greedyPolynomial (es : List Bool) : ℤ[X] :=
    ∑ a : Equiv.Perm (Fin (es.length+1)), X^((greedyScan es a).2)

theorem actual_permutation_term (es : List Bool) (e : Bool)
    (p : Fin (es.length+2)) (a : Equiv.Perm (Fin (es.length+1)))
    (j : Fin (es.length+2)) :
    (if (greedyScan (e::es) (permInsert p a)).1=j then
      (X:ℤ[X])^((greedyScan (e::es) (permInsert p a)).2) else 0) =
    (if newRank e (greedyScan es a).1.val p.val=j.val then
      (if records e (greedyScan es a).1.val p.val then X else 1) else 0) *
      X^((greedyScan es a).2) := by
  obtain ⟨hh,hk⟩ := greedy_insert_exact es e p a
  simp only [Fin.ext_iff,hh,hk]
  split_ifs <;> simp [pow_succ,mul_comm]

theorem exact_permutation_endpoints (es : List Bool) (j : Fin (es.length+1)) :
    endpointGreedy es j = recordHistories es j := by
  classical
  induction es with
  | nil =>
    have hh : ∀ i j : Fin 1, i=j := fun i j => Subsingleton.elim i j
    simp [endpointGreedy,greedyScan,recordHistories,hh,show (0 : Fin 1) = j from hh _ _]
  | cons e es ih =>
    unfold endpointGreedy
    change (∑ a : Equiv.Perm (Fin (es.length+2)), _) = _
    rw [← (Fintype.sum_equiv (permInsertEquiv (es.length+1)) _ _ (fun _ => rfl))]
    rw [Fintype.sum_prod_type]
    change (∑ p : Fin (es.length+2), ∑ a : Equiv.Perm (Fin (es.length+1)),
      (if (greedyScan (e::es) (permInsert p a)).1=j then
        (X:ℤ[X])^((greedyScan (e::es) (permInsert p a)).2) else 0)) = _
    simp_rw [actual_permutation_term]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    have hf (a : Equiv.Perm (Fin (es.length+1))) :
        (∑ p : Fin (es.length+2),
          if newRank e (greedyScan es a).1.val p.val=j.val then
            (if records e (greedyScan es a).1.val p.val then X else 1) else (0:ℤ[X])) =
          insertionWeight e (es.length+1) (greedyScan es a).1.val j.val := by
      unfold insertionWeight
      exact Fin.sum_univ_eq_sum_range (fun p : ℕ =>
        if newRank e (greedyScan es a).1.val p=j.val then
          (if records e (greedyScan es a).1.val p then X else 1) else (0:ℤ[X])) _
    simp_rw [hf]
    change (∑ a : Equiv.Perm (Fin (es.length+1)),
      insertionWeight e (es.length+1) (greedyScan es a).1.val j.val * X^((greedyScan es a).2)) = _
    rw [recordHistories]
    simp_rw [←ih,endpointGreedy,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [mul_ite,mul_zero]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

theorem exact_permutation_polynomial (es : List Bool) :
    greedyPolynomial es = fenceRecPoly es := by
  classical
  rw [← all_record_histories,← Finset.sum_congr rfl (fun j _ => exact_permutation_endpoints es j)]
  unfold greedyPolynomial endpointGreedy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

theorem exact_permutation_ratio (es : List Bool) (i : ℕ) :
    (greedyPolynomial es).coeff i * stirling (es.length+1) (i+1) ≤
      (greedyPolynomial es).coeff (i+1) * stirling (es.length+1) i := by
  rw [exact_permutation_polynomial]
  exact fenceRec_stirling_ratio es i

#print axioms exact_permutation_polynomial
#print axioms exact_permutation_ratio

/-- The precise remaining input is the published weak-map evaluation
identity for literal permutations, not any fact about the local recurrence. -/
theorem actual_order_ratio_of_published_transfer
    (es : List Bool) (p : ℤ[X]) (i : ℕ)
    (hp : NormalizedOrder es p)
    (publishedTransfer : NormalizedOrder es (greedyPolynomial es)) :
    p.coeff i * stirling (es.length+1) (i+1) ≤
      p.coeff (i+1) * stirling (es.length+1) i := by
  rw [order_unique hp publishedTransfer]
  exact exact_permutation_ratio es i

#print axioms actual_order_ratio_of_published_transfer
end Fence1109
