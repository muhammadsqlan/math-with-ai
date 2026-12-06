import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Broadcast1485

theorem lower3_arith (n t d : ℝ) (hn : 2≤n) (t0 : 0≤t) (d0 : 0<d)
    (hd : d≤4*(2*n+1)^2) (ht : 2*(2*n-3)^2≤3*t) :
    1/6 - 1/n ≤ t/d := by
  have n0 : 0<n := by linarith
  have pos : 0<6*(2*n+1)^2 := by positivity
  calc
    _ = (n-6)/(6*n) := by field_simp <;> ring
    _ ≤ (2*n-3)^2/(6*(2*n+1)^2) :=
      (div_le_div_iff₀ (by positivity) pos).2 (by nlinarith only [sq_nonneg n,hn])
    _ ≤ _ := (div_le_div_iff₀ pos d0).2 (by
      have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg (2*n-3))
      have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (2*n+1))
      nlinarith only [hm,ht'])

theorem upper3_arith (n t d : ℝ) (hn : 2≤n) (t0 : 0≤t) (d0 : 0<d)
    (hd : 4*(2*n-1)^2≤d) (ht : 3*t≤2*(2*n+1)^2+2*(2*n+1)) :
    t/d ≤ 1/6 + 4/n := by
  have n0 : 0<n := by linarith
  have b0 : 0<2*n-1 := by linarith
  have pos : 0<6*(2*n-1)^2 := by positivity
  calc
    _ ≤ ((2*n+1)^2+(2*n+1))/(6*(2*n-1)^2) :=
      (div_le_div_iff₀ d0 pos).2 (by
        have c0 : 0 ≤ (2*n+1)^2+(2*n+1) := by positivity
        have a := mul_le_mul_of_nonneg_right hd c0
        have b := mul_le_mul_of_nonneg_right ht (sq_nonneg (2*n-1))
        nlinarith only [a,b])
    _ ≤ (n+24)/(6*n) :=
      (div_le_div_iff₀ pos (by positivity)).2 (by nlinarith only [sq_nonneg (n-2),hn])
    _ = _ := by field_simp <;> ring

theorem lower2_arith (n t d : ℝ) (hn : 2≤n) (t0 : 0≤t) (d0 : 0<d)
    (hd : d≤4*(2*n+1)^2) (ht : 2*(2*n-1)^2≤t) :
    1/2 - 2/n ≤ t/d := by
  have n0 : 0<n := by linarith
  have pos : 0<2*(2*n+1)^2 := by positivity
  calc
    _ = (n-4)/(2*n) := by field_simp <;> ring
    _ ≤ (2*n-1)^2/(2*(2*n+1)^2) :=
      (div_le_div_iff₀ (by positivity) pos).2 (by nlinarith only [sq_nonneg n,hn])
    _ ≤ _ := (div_le_div_iff₀ pos d0).2 (by
      have a := mul_le_mul_of_nonneg_right hd (sq_nonneg (2*n-1))
      have b := mul_le_mul_of_nonneg_right ht (sq_nonneg (2*n+1))
      nlinarith only [a,b])

theorem upper2_arith (n t d : ℝ) (hn : 2≤n) (t0 : 0≤t) (d0 : 0<d)
    (hd : 4*(2*n-1)^2≤d) (ht : t≤2*(2*n+1)^2) :
    t/d ≤ 1/2 + 4/n := by
  have n0 : 0<n := by linarith
  have b0 : 0<2*n-1 := by linarith
  have pos : 0<2*(2*n-1)^2 := by positivity
  calc
    _ ≤ (2*n+1)^2/(2*(2*n-1)^2) := (div_le_div_iff₀ d0 pos).2 (by
      have a := mul_le_mul_of_nonneg_right hd (sq_nonneg (2*n+1))
      have b := mul_le_mul_of_nonneg_right ht (sq_nonneg (2*n-1))
      nlinarith only [a,b])
    _ ≤ (n+8)/(2*n) :=
      (div_le_div_iff₀ pos (by positivity)).2 (by nlinarith only [sq_nonneg (n-2),hn])
    _ = _ := by field_simp <;> ring

def SeqLimit (s : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n-d| < ε

theorem eventually_small (c ε : ℝ) (hε : 0<ε) (N : ℕ) :
    ∃ M : ℕ, N≤M ∧ ∀ n≥M, c/(n:ℝ)<ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (c/ε))
  refine ⟨max N k,le_max_left _ _,?_⟩
  intro n hn
  have hkn : (k:ℝ)≤n := by exact_mod_cast (le_max_right N k).trans hn
  have hn1 : 0<(n:ℝ) := by linarith only [le_max_left (1:ℝ) (c/ε),hk,hkn]
  have hc : c/ε < (n:ℝ) := (lt_of_le_of_lt (le_max_right (1:ℝ) (c/ε)) hk).trans_le hkn
  exact (div_lt_iff₀ hn1).2 (by rw [mul_comm]; exact (div_lt_iff₀ hε).1 hc)

theorem limit_is_lower_bounded {s : ℕ → ℝ} {a d c : ℝ}
    (h : SeqLimit s d) (lower : ∀ n : ℕ, n≥2 → a-c/(n:ℝ) ≤ s n) : a≤d := by
  by_contra! ha
  let ε := (a-d)/2
  have pos : 0<ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := h ε pos
  obtain ⟨M,hM,hM'⟩ := eventually_small c ε pos (max N 2)
  have ha2 := lower M (le_trans (le_max_right N 2) hM)
  have close := (abs_lt.mp (hN M (le_trans (le_max_left _ _) hM))).2
  have small := hM' M (le_refl _)
  dsimp [ε] at close small
  linarith

theorem limit_from_error {s : ℕ → ℝ} {a : ℝ}
    (bounds : ∀ n : ℕ, n≥2 → a-4/(n:ℝ) ≤ s n ∧ s n≤a+4/(n:ℝ)) : SeqLimit s a := by
  intro ε hε
  obtain ⟨M,hM,hs⟩ := eventually_small 4 ε hε 2
  refine ⟨M,?_⟩
  intro n hn
  have b := bounds n (hM.trans hn)
  have small := hs n hn
  exact abs_lt.mpr ⟨by linarith only [b.1,small],by linarith only [b.2,small]⟩

#print axioms lower3_arith
#print axioms upper3_arith
#print axioms limit_is_lower_bounded
#print axioms limit_from_error
end Broadcast1485
