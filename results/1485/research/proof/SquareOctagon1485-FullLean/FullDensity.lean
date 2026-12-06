import DensityArithmetic
import OctagonPatches
import PeriodCount
noncomputable section
namespace Broadcast1485

def patchRatio (T : Placement) (n : ℕ) : ℝ :=
  (towerCount T (octagonPatch n):ℝ) / ((octagonPatch n).card:ℝ)

def feasibleDensity3 : Set ℝ := {d | ∃ T : Placement, covered3 T ∧ SeqLimit (patchRatio T) d}
def feasibleDensity2 : Set ℝ := {d | ∃ T : Placement, covered2 T ∧ SeqLimit (patchRatio T) d}

theorem patch_data (n : ℕ) (hn : 2≤n) :
    2≤(n:ℝ) ∧ 0<((octagonPatch n).card:ℝ) ∧
    4*(2*(n:ℝ)-1)^2≤((octagonPatch n).card:ℝ) ∧
    ((octagonPatch n).card:ℝ)≤4*(2*(n:ℝ)+1)^2 := by
  have hn' : 1≤n := by omega
  have hsub : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    have hh : ((n-1:ℕ):ℝ)+1=(n:ℝ) := by exact_mod_cast (Nat.sub_add_cancel hn')
    linarith
  have h1 : 4*(2*((n-1:ℕ):ℝ)+1)^2 ≤ ((octagonPatch n).card:ℝ) := by
    exact_mod_cast octagon_card_lower n hn'
  have h2 : ((octagonPatch n).card:ℝ) ≤ 4*(2*(n:ℝ)+1)^2 := by
    exact_mod_cast octagon_card_upper n
  have h3 : 2≤(n:ℝ) := by exact_mod_cast hn
  rw [hsub] at h1
  have h1' : 4*(2*(n:ℝ)-1)^2 ≤ ((octagonPatch n).card:ℝ) := by
    convert h1 using 1 <;> ring
  have hp : 0<4*(2*(n:ℝ)-1)^2 := by
    have nb : 0<2*(n:ℝ)-1 := by linarith
    positivity
  exact ⟨h3,lt_of_lt_of_le hp h1',h1',h2⟩

theorem ratio_lower3 (T : Placement) (H : covered3 T) (n : ℕ) (hn : 2≤n) :
    1/6-1/(n:ℝ) ≤ patchRatio T n := by
  obtain ⟨hn',hd,_,maxd⟩ := patch_data n hn
  have h : 2*(2*((n-2:ℕ):ℝ)+1)^2 ≤ 3*(towerCount T (octagonPatch n):ℝ) := by
    exact_mod_cast octagon_3_lower T H n hn
  have hsub : ((n-2:ℕ):ℝ) = (n:ℝ)-2 := by exact Nat.cast_sub hn
  rw [hsub] at h
  have h' : 2*(2*(n:ℝ)-3)^2 ≤ 3*(towerCount T (octagonPatch n):ℝ) := by
    convert h using 1 <;> ring
  exact lower3_arith _ _ _ hn' (by positivity) hd maxd h'

theorem ratio_lower2 (T : Placement) (H : covered2 T) (n : ℕ) (hn : 2≤n) :
    1/2-2/(n:ℝ) ≤ patchRatio T n := by
  obtain ⟨hn',hd,_,maxd⟩ := patch_data n hn
  have h1 : 1≤n := by omega
  have h : 2*(2*((n-1:ℕ):ℝ)+1)^2 ≤ (towerCount T (octagonPatch n):ℝ) := by
    exact_mod_cast octagon_2_lower T H n h1
  have hsub : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    have hh : ((n-1:ℕ):ℝ)+1=(n:ℝ) := by exact_mod_cast (Nat.sub_add_cancel h1)
    linarith
  rw [hsub] at h
  have h' : 2*(2*(n:ℝ)-1)^2 ≤ (towerCount T (octagonPatch n):ℝ) := by
    convert h using 1 <;> ring
  exact lower2_arith _ _ _ hn' (by positivity) hd maxd h'

theorem ratio_upper_period (n : ℕ) (hn : 2≤n) :
    patchRatio periodThree n ≤ 1/6+4/(n:ℝ) := by
  obtain ⟨hn',hd,mind,_⟩ := patch_data n hn
  have h := (Nat.mul_le_mul_left 3 (towers_monotone periodThree (patch_inside n))).trans
    (period_box_error n).2
  have hs : 3*(towerCount periodThree (octagonPatch n):ℝ) ≤
      2*(2*(n:ℝ)+1)^2+2*(2*(n:ℝ)+1) := by exact_mod_cast h
  exact upper3_arith _ _ _ hn' (by positivity) hd mind hs

theorem ratio_upper_pair (n : ℕ) (hn : 2≤n) :
    patchRatio oppositePair n ≤ 1/2+4/(n:ℝ) := by
  obtain ⟨hn',hd,mind,_⟩ := patch_data n hn
  have h := towers_monotone oppositePair (patch_inside n)
  rw [pair_box_count] at h
  have hs : (towerCount oppositePair (octagonPatch n):ℝ) ≤
      2*(2*(n:ℝ)+1)^2 := by exact_mod_cast h
  exact upper2_arith _ _ _ hn' (by positivity) hd mind hs

theorem period_three_exact_density : SeqLimit (patchRatio periodThree) (1/6) := by
  apply limit_from_error
  intro n hn
  have hn0 : 0<(n:ℝ) := by positivity
  have lo := ratio_lower3 periodThree period_three_is_broadcast n hn
  have hi := ratio_upper_period n hn
  exact ⟨(sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤4) hn0.le) _).trans lo,hi⟩

theorem opposite_pair_exact_density : SeqLimit (patchRatio oppositePair) (1/2) := by
  apply limit_from_error
  intro n hn
  have hn0 : 0<(n:ℝ) := by positivity
  have lo := ratio_lower2 oppositePair pair_is_broadcast n hn
  have hi := ratio_upper_pair n hn
  exact ⟨(sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (2:ℝ)≤4) hn0.le) _).trans lo,hi⟩

/-- Definition 4.2's minimum, over all broadcasts whose density exists. -/
theorem exact_density_3_2 : IsLeast feasibleDensity3 (1/6) := by
  refine ⟨⟨periodThree,period_three_is_broadcast,period_three_exact_density⟩,?_⟩
  rintro d ⟨T,H,limit⟩
  exact limit_is_lower_bounded limit (ratio_lower3 T H)

theorem exact_density_2_2 : IsLeast feasibleDensity2 (1/2) := by
  refine ⟨⟨oppositePair,pair_is_broadcast,opposite_pair_exact_density⟩,?_⟩
  rintro d ⟨T,H,limit⟩
  exact limit_is_lower_bounded limit (ratio_lower2 T H)

#print axioms exact_density_3_2
#print axioms exact_density_2_2
#print axioms period_three_exact_density
#print axioms ratio_lower3
end Broadcast1485
