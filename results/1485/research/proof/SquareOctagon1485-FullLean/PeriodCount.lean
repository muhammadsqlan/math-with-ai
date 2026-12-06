import BroadcastBox
open scoped BigOperators
namespace Broadcast1485
open Port

theorem three_along (x y : ℤ) :
    localTowers periodThree (x,y) +
    localTowers periodThree (x,y+1) +
    localTowers periodThree (x,y+2) = 2 := by
  simp only [period_three_count]
  split_ifs <;> omega

def rowRun (x start : ℤ) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, localTowers periodThree (x,start+(t:ℤ))

theorem row_count_add_three (x start : ℤ) (m : ℕ) :
    rowRun x start (m+3) = rowRun x start m + 2 := by
  unfold rowRun
  rw [show m+3=(m+1+1+1) by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have h := three_along x (start+(m:ℤ))
  simp only [Nat.cast_add,Nat.cast_one] at ⊢
  have h1 : start + ((m:ℤ)+1) = start+(m:ℤ)+1 := by omega
  have h2 : start + ((m:ℤ)+1+1) = start+(m:ℤ)+2 := by omega
  norm_num only [Nat.cast_ofNat] at ⊢
  rw [h1] <;> try rw [h2]
  have h2' : start+((m:ℤ)+2)=start+(m:ℤ)+2 := by omega
  rw [h2']
  omega

theorem row_count_error (x start : ℤ) (m : ℕ) :
    2*m ≤ 3*rowRun x start m + 2 ∧ 3*rowRun x start m ≤ 2*m+2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases h : 3 ≤ m
      · have h' := ih (m-3) (by omega)
        have hi := row_count_add_three x start (m-3)
        rw [show m-3+3=m by omega] at hi
        omega
      · have hm : m=0 ∨ m=1 ∨ m=2 := by omega
        rcases hm with rfl|rfl|rfl <;> unfold rowRun <;>
          simp [Finset.sum_range_succ,period_three_count]
        all_goals split_ifs <;> omega

theorem interval_as_image (r : ℕ) :
    interval r = (Finset.range (2*r+1)).image (fun t : ℕ => -(r:ℤ)+(t:ℤ)) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · intro h
    have hh : -(r:ℤ) ≤ y ∧ y ≤ (r:ℤ) := Finset.mem_Icc.mp h
    refine ⟨Int.toNat (y+(r:ℤ)),Finset.mem_range.mpr ?_,?_⟩ <;> omega
  · rintro ⟨k,hk,rfl⟩
    have hs := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem row_interval (x : ℤ) (r : ℕ) :
    (∑ y ∈ interval r, localTowers periodThree (x,y)) = rowRun x (-(r:ℤ)) (2*r+1) := by
  rw [interval_as_image, Finset.sum_image]
  · rfl
  · intro a _ b _ h
    omega

theorem period_box_error (r : ℕ) :
    2*(2*r+1)^2 ≤ 3*towerCount periodThree (vertices r)+2*(2*r+1) ∧
    3*towerCount periodThree (vertices r) ≤ 2*(2*r+1)^2+2*(2*r+1) := by
  rw [towers_in_vertices,box]
  have hsum : (∑ l ∈ (interval r).product (interval r), localTowers periodThree l) =
      ∑ x ∈ interval r, ∑ y ∈ interval r, localTowers periodThree (x,y) :=
    Finset.sum_product _ _ (fun l : Location => localTowers periodThree l)
  rw [hsum]
  have hl := Finset.sum_le_sum (s:=interval r)
    (fun x _ => (row_count_error x (-(r:ℤ)) (2*r+1)).1)
  have hu := Finset.sum_le_sum (s:=interval r)
    (fun x _ => (row_count_error x (-(r:ℤ)) (2*r+1)).2)
  simp only [← row_interval,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,interval_card,nsmul_eq_mul] at hl hu
  constructor <;> nlinarith only [hl,hu]

#print axioms row_count_error
#print axioms period_box_error
end Broadcast1485
