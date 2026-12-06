import FenceRatio1109
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Fence1109
open Polynomial
open scoped BigOperators

noncomputable def listPoly (ds : List ℤ) : ℤ[X] :=
  (ds.map (fun d => X+C d)).prod

theorem coeffs_negative (ds : List ℤ) {i : ℤ} (hi : i<0) :
    coeffs ds i = 0 := by
  induction ds generalizing i with
  | nil => simp [coeffs,base,ne_of_lt hi]
  | cons d ds ih =>
    change coeffs ds (i-1)+d*coeffs ds i = 0
    rw [ih (by omega),ih hi,mul_zero,zero_add]

theorem coeff_listPoly (ds : List ℤ) (i : ℕ) :
    (listPoly ds).coeff i = coeffs ds i := by
  induction ds generalizing i with
  | nil => by_cases h : i=0 <;> simp [listPoly,coeffs,base,coeff_one,h]
  | cons d ds ih =>
    change ((X+C d)*listPoly ds).coeff i = _
    change ((X+C d)*listPoly ds).coeff i = coeffs ds (↑i-1)+d*coeffs ds i
    rw [add_mul,coeff_add,coeff_C_mul,ih]
    cases i with
    | zero => simp [coeffs_negative ds (by omega : (-1:ℤ)<0)]
    | succ i =>
      have hc : (((i+1 : ℕ) : ℤ)-1) = (i:ℤ) := by omega
      simpa [coeff_X_mul,hc] using ih i

noncomputable def rowPoly (r : List (List ℤ)) : ℤ[X] := (r.map listPoly).sum

theorem coeff_rowPoly (r : List (List ℤ)) (i : ℕ) :
    (rowPoly r).coeff i = sumSeq (r.map coeffs) i := by
  simp [rowPoly,sumSeq,coeff_list_sum_map,List.map_map,Function.comp_def,coeff_listPoly]

/-- Zero-based rank transition: use the genuine upward rule, or
its reversal n-1-h and n-j for a downward edge. -/
def edgeFactor (up : Bool) (n h j : ℕ) : Option ℤ :=
  if up then
    if h+1=j then some j else if h+1<j then some 0 else none
  else
    if h=j then some (n-j : ℕ) else if j<h then some 0 else none

def addFactor (d : Option ℤ) (r : List (List ℤ)) : List (List ℤ) :=
  match d with
  | none => []
  | some x => r.map (x::·)

def transition {n : ℕ} (e : Bool) (r : Fin n → List (List ℤ)) (j : Fin (n+1)) :
    List (List ℤ) :=
  (List.ofFn fun h : Fin n => addFactor (edgeFactor e n h.val j.val) (r h)).flatten

def cap : ℕ → List ℤ
  | 0 => []
  | n+1 => n :: cap n

def histories : (es : List Bool) → Fin (es.length+1) → List (List ℤ)
  | [], _ => [[0]]
  | e::es, j => transition e (histories es) j

noncomputable def fenceRecPoly (es : List Bool) : ℤ[X] :=
  rowPoly ((List.ofFn (histories es)).flatten)

theorem edgeFactor_bounded (e : Bool) (n h j : ℕ) (hj : j≤n) {d : ℤ}
    (hd : edgeFactor e n h j = some d) : 0≤d ∧ d≤n := by
  cases e with
  | false =>
    by_cases h₁ : h=j
    · simp [edgeFactor,h₁] at hd
      omega
    · by_cases h₂ : j<h
      · simp [edgeFactor,h₁,h₂] at hd
        omega
      · simp [edgeFactor,h₁,h₂] at hd
  | true =>
    by_cases h₁ : h+1=j
    · simp [edgeFactor,h₁] at hd
      omega
    · by_cases h₂ : h+1<j
      · simp [edgeFactor,h₁,h₂] at hd
        omega
      · simp [edgeFactor,h₁,h₂] at hd

theorem mem_transition {n : ℕ} {e : Bool} {r : Fin n → List (List ℤ)} {j : Fin (n+1)}
    {w : List ℤ} (hw : w ∈ transition e r j) :
    ∃ (h : Fin n) (d : ℤ) (v : List ℤ), edgeFactor e n h.val j.val = some d ∧
      v ∈ r h ∧ w = d::v := by
  obtain ⟨old,ho,hw⟩ := List.mem_flatten.mp hw
  obtain ⟨h,rfl⟩ := List.mem_ofFn.mp ho
  cases hD : edgeFactor e n h.val j.val with
  | none => simp [addFactor,hD] at hw
  | some d =>
    rw [hD,addFactor] at hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨h,d,v,hD,hv,rfl⟩

theorem histories_bounded (es : List Bool) (j : Fin (es.length+1)) (b : List ℤ)
    (hb : b ∈ histories es j) : Bounded b (cap (es.length+1)) := by
  induction es generalizing b with
  | nil =>
    change b ∈ [[0]] at hb
    rw [List.mem_singleton.mp hb]
    exact Bounded.cons le_rfl le_rfl Bounded.nil
  | cons e es ih =>
    obtain ⟨h,d,v,hd,hv,rfl⟩ := mem_transition hb
    obtain ⟨hd0,hdn⟩ := edgeFactor_bounded e _ _ _ (by have := j.isLt; simp at this; omega) hd
    exact Bounded.cons hd0 hdn (ih h v hv)

theorem fenceRec_ratio (es : List Bool) (i : ℕ) :
    (fenceRecPoly es).coeff i * (listPoly (cap (es.length+1))).coeff (i+1) ≤
    (fenceRecPoly es).coeff (i+1) * (listPoly (cap (es.length+1))).coeff i := by
  simp only [fenceRecPoly,coeff_rowPoly,coeff_listPoly]
  have ht := sharp_sum_of_products ((List.ofFn (histories es)).flatten) _ (by
    intro b hb
    obtain ⟨r,hr,hbr⟩ := List.mem_flatten.mp hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact histories_bounded es j b hbr) (i:ℤ)
  simpa using ht

#print axioms histories_bounded
#print axioms fenceRec_ratio

theorem row_append (a b : List (List ℤ)) : rowPoly (a++b)=rowPoly a+rowPoly b := by
  simp [rowPoly]

theorem row_flatten {n : ℕ} (a : Fin n → List (List ℤ)) :
    rowPoly (List.ofFn a).flatten = ∑ h, rowPoly (a h) := by
  induction n with
  | zero => simp [rowPoly]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,row_append,Fin.sum_univ_succ,ih]

noncomputable def multiplier : Option ℤ → ℤ[X]
  | none => 0
  | some d => X+C d

theorem row_addFactor (x : Option ℤ) (a : List (List ℤ)) :
    rowPoly (addFactor x a) = multiplier x * rowPoly a := by
  cases x with
  | none => simp [addFactor,multiplier,rowPoly]
  | some x =>
    induction a with
    | nil => simp [addFactor,rowPoly]
    | cons a as ih =>
      have h : listPoly (x::a) = (X+C x)*listPoly a := rfl
      simpa only [addFactor,List.map_cons,rowPoly,List.sum_cons,multiplier,mul_add,h] using
        congrArg (fun p : ℤ[X] => (X+C x)*listPoly a+p) ih

/-- The polynomial transfer for both directions, with the same
    endpoints and multiplicities as the explicit factor enumeration. -/
theorem actual_recurrence {n : ℕ} (e : Bool) (r : Fin n → List (List ℤ)) (j : Fin (n+1)) :
    rowPoly (transition e r j) =
      ∑ h : Fin n, multiplier (edgeFactor e n h.val j.val) * rowPoly (r h) := by
  unfold transition
  rw [row_flatten]
  congr 1
  funext h
  exact row_addFactor _ _

theorem row_chain (l : ℕ) (j : Fin ((List.replicate l true).length+1)) :
    rowPoly (histories (List.replicate l true) j) =
      if j.val=l then listPoly (cap (l+1)) else 0 := by
  classical
  induction l with
  | zero =>
    have h : j.val=0 := by have hj : j.val<1 := j.isLt; omega
    simp [h,histories,rowPoly,cap]
  | succ l ih =>
    change rowPoly (transition true (histories (List.replicate l true)) j) = _
    rw [actual_recurrence]
    let hlast : Fin ((List.replicate l true).length+1) := ⟨l,by simp⟩
    rw [Finset.sum_eq_single hlast]
    · have hh := ih hlast
      change rowPoly (histories _ hlast) = if l=l then _ else _ at hh
      rw [if_pos rfl] at hh
      rw [hh]
      simp only [List.length_replicate]
      change multiplier (edgeFactor true (l+1) l j.val) * listPoly (cap (l+1)) = _
      by_cases hj : j.val=l+1
      · simp [edgeFactor,hj,multiplier,cap,listPoly]
      · have hlt : ¬ l+1 < j.val := by have := j.isLt; simp at this; omega
        simp [edgeFactor,hj,Ne.symm hj,hlt,multiplier]
    · intro h hh hne
      have ht := ih h
      have hv : h.val ≠ l := fun hv => hne (Fin.ext hv)
      simp [hv] at ht
      rw [ht,mul_zero]
    · simp

theorem consistently_ascending (l : ℕ) :
    fenceRecPoly (List.replicate l true) = listPoly (cap (l+1)) := by
  classical
  unfold fenceRecPoly
  rw [row_flatten]
  let last : Fin ((List.replicate l true).length+1) := ⟨l,by simp⟩
  rw [Finset.sum_eq_single last]
  · have ht := row_chain l last
    simpa [last] using ht
  · intro j hj hjn
    have ht := row_chain l j
    have hv : j.val ≠ l := fun hv => hjn (Fin.ext hv)
    simpa [hv] using ht
  · simp

#print axioms actual_recurrence
#print axioms consistently_ascending

/-- Unsigned Stirling numbers of the first kind, via their standard recurrence. -/
def stirling : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => n * stirling n 0
  | n+1,k+1 => stirling n k + n * stirling n (k+1)

theorem stirling_cap (n k : ℕ) : (listPoly (cap n)).coeff k = (stirling n k : ℤ) := by
  rw [coeff_listPoly]
  induction n generalizing k with
  | zero => by_cases hk : k=0 <;> simp [stirling,cap,coeffs,base,hk]
  | succ n ih =>
    cases k with
    | zero =>
      change coeffs (cap n) (-1) + (n:ℤ)*coeffs (cap n) 0 = _
      rw [coeffs_negative _ (by omega),zero_add,stirling,Nat.cast_mul,←ih 0]
      simp
    | succ k =>
      change coeffs (cap n) (↑(k+1:ℕ)-1) + (n:ℤ)*coeffs (cap n) (↑(k+1:ℕ)) = _
      rw [show (↑(k+1:ℕ):ℤ)-1=k by omega,ih,ih,stirling,Nat.cast_add,Nat.cast_mul]

theorem fenceRec_stirling_ratio (es : List Bool) (i : ℕ) :
    (fenceRecPoly es).coeff i * stirling (es.length+1) (i+1) ≤
      (fenceRecPoly es).coeff (i+1) * stirling (es.length+1) i := by
  simpa only [stirling_cap] using fenceRec_ratio es i

#print axioms stirling_cap
#print axioms fenceRec_stirling_ratio
end Fence1109
