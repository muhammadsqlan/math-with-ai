import FenceRecurrence1109

namespace Fence1109
open Polynomial
open scoped BigOperators

/-- The exact threshold after inserting a new rank in a standardized prefix. -/
def newRank (e : Bool) (h x : ℕ) : ℕ :=
  if e then (if h<x then x else h+1) else (if x≤h then x else h)

/-- Whether insertion produces a strict record against the old threshold. -/
def records (e : Bool) (h x : ℕ) : Prop :=
  if e then h<x else x≤h
instance (e h x) : Decidable (records e h x) := by
  unfold records
  split <;> infer_instance

noncomputable def insertionWeight (e : Bool) (n h j : ℕ) : ℤ[X] :=
  ∑ x ∈ Finset.range (n+1), if newRank e h x=j then
    (if records e h x then X else 1) else 0

theorem insertion_exact (e : Bool) (n h j : ℕ) (hh : h<n) (hj : j≤n) :
    insertionWeight e n h j = multiplier (edgeFactor e n h j) := by
  unfold insertionWeight
  cases e with
  | true =>
    have hex (x : ℕ) : (if newRank true h x=j then
        (if records true h x then X else 1) else (0:ℤ[X])) =
      (if x=j ∧ h<j then X else 0)+(if h+1=j ∧ x≤h then 1 else 0) := by
      unfold newRank records
      simp only [if_pos rfl, if_true, if_false]
      split_ifs <;> first | omega | simp
    simp_rw [hex]
    rw [Finset.sum_add_distrib]
    have h₁ : (∑ x ∈ Finset.range (n+1), if x=j ∧ h<j then (X:ℤ[X]) else 0) =
        if h<j then X else 0 := by
      by_cases ht : h<j
      · simp [ht,Finset.sum_ite_eq',Finset.mem_range,show j<n+1 by omega]
      · simp [ht]
    have h₂ : (∑ x ∈ Finset.range (n+1), if h+1=j ∧ x≤h then (1:ℤ[X]) else 0) =
        if h+1=j then C ((h+1 : ℕ):ℤ) else 0 := by
      by_cases ht : h+1=j
      · simp only [ht,true_and,if_true]
        rw [←Finset.sum_filter]
        have he : ((Finset.range (n+1)).filter fun x => x≤h) = Finset.range (h+1) := by
          ext x; simp; omega
        rw [he]
        simp
        exact_mod_cast ht
      · simp [ht]
    rw [h₁,h₂]
    by_cases ht : h+1=j
    · have hi : h<j := by omega
      simp [edgeFactor,ht,hi,multiplier]
    · by_cases hi : h<j
      · have hii : h+1<j := by omega
        simp [edgeFactor,ht,hi,hii,multiplier]
      · have hii : ¬h+1<j := by omega
        simp [edgeFactor,ht,hi,hii,multiplier]
  | false =>
    have hex (x : ℕ) : (if newRank false h x=j then
        (if records false h x then X else 1) else (0:ℤ[X])) =
      (if x=j ∧ j≤h then X else 0)+(if h=j ∧ h<x then 1 else 0) := by
      unfold newRank records
      simp only [Bool.false_eq_true, if_true, if_false]
      split_ifs <;> first | omega | simp
    simp_rw [hex]
    rw [Finset.sum_add_distrib]
    have h₁ : (∑ x ∈ Finset.range (n+1), if x=j ∧ j≤h then (X:ℤ[X]) else 0) =
        if j≤h then X else 0 := by
      by_cases ht : j≤h
      · simp [ht,Finset.sum_ite_eq',Finset.mem_range,show j<n+1 by omega]
      · simp [ht]
    have h₂ : (∑ x ∈ Finset.range (n+1), if h=j ∧ h<x then (1:ℤ[X]) else 0) =
        if h=j then C ((n-h : ℕ):ℤ) else 0 := by
      by_cases ht : h=j
      · simp only [ht,true_and,if_true]
        rw [←Finset.sum_filter]
        have he : ((Finset.range (n+1)).filter fun x => j<x) = Finset.Ico (j+1) (n+1) := by
          ext x; simp; omega
        rw [he]
        simp <;> omega
      · simp [ht]
    rw [h₁,h₂]
    by_cases ht : h=j
    · simp [edgeFactor,ht,multiplier]
    · by_cases hi : j<h
      · simp [edgeFactor,ht,hi,le_of_lt hi,multiplier]
      · have hii : ¬j≤h := by omega
        simp [edgeFactor,ht,hi,hii,multiplier]

#print axioms insertion_exact

/-- Counts standardized rank-insertion histories, weighted by X for each
    strict new record, with the initial item always counted as a record. -/
noncomputable def recordHistories : (es : List Bool) → Fin (es.length+1) → ℤ[X]
  | [], _ => X
  | e::es, j =>
    ∑ h : Fin (es.length+1),
      insertionWeight e (es.length+1) h.val j.val * recordHistories es h

theorem endpoint_record_histories (es : List Bool) (j : Fin (es.length+1)) :
    recordHistories es j = rowPoly (histories es j) := by
  induction es with
  | nil => simp [recordHistories,rowPoly,histories,listPoly]
  | cons e es ih =>
    change (∑ h : Fin (es.length+1), _) = rowPoly (transition e (histories es) j)
    rw [actual_recurrence]
    apply Finset.sum_congr rfl
    intro h hh
    rw [insertion_exact _ _ _ _ h.isLt (by have := j.isLt; change j.val < es.length+1+1 at this; omega), ih]

theorem all_record_histories (es : List Bool) :
    (∑ j, recordHistories es j) = fenceRecPoly es := by
  unfold fenceRecPoly
  rw [row_flatten]
  exact Finset.sum_congr rfl (fun j _ => endpoint_record_histories es j)

#print axioms endpoint_record_histories
#print axioms all_record_histories
end Fence1109
