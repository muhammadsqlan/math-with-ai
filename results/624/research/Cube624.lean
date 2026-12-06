import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace Cube624
open scoped BigOperators

noncomputable def z (d : ℕ) (t : ℝ) : ℝ := (d : ℝ) / 2 - t * Real.sqrt d

-- The positive-part form of Pournin's (51) for d ≥ 2.
noncomputable def sectionFormula (d : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt d / ((d - 1).factorial : ℝ) *
    ∑ k ∈ Finset.range (d + 1),
      (-1 : ℝ)^k * (d.choose k : ℝ) * (max (z d t - k) 0)^(d - 1)

theorem corner {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (h0 : 0 < z d t) (h1 : z d t < 1) :
    sectionFormula d t = Real.sqrt d / ((d - 1).factorial : ℝ) * (z d t)^(d - 1) := by
  unfold sectionFormula
  rw [Finset.sum_eq_single 0]
  · simp [max_eq_left h0.le]
  · intro k _ hne
    have hnat : 1 ≤ k := by omega
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hnat
    have hle : z d t - k ≤ 0 := by linarith
    have he : d - 1 ≠ 0 := by omega
    simp [max_eq_right hle, he]
  · simp

theorem counterexample {α : ℝ} (hα : α < 697309 / 1000000) :
    α < 7 / 10 ∧ (7 / 10 : ℝ) < 1 / Real.sqrt 2 ∧
      sectionFormula 5 (7 / 10) < sectionFormula 4 (7 / 10) := by
  have rlo : (2236 : ℝ) / 1000 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have rhi : Real.sqrt 5 < (2237 : ℝ) / 1000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have r4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have z4 : z 4 (7 / 10) = 3 / 5 := by norm_num [z, r4]
  have z5lo : 0 < z 5 (7 / 10) := by unfold z; norm_num; linarith
  have z5hi : z 5 (7 / 10) < 187 / 200 := by unfold z; norm_num; linarith
  have I4 : sectionFormula 4 (7 / 10) = 9 / 125 := by
    rw [corner (by decide) (by rw [z4]; norm_num) (by rw [z4]; norm_num), z4]
    norm_num [Nat.factorial, r4]
  refine ⟨by linarith, ?_, ?_⟩
  · apply (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    have h : Real.sqrt 2 < (10 : ℝ) / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  · rw [I4, corner (by decide) z5lo (by linarith)]
    norm_num [Nat.factorial]
    calc
      Real.sqrt 5 / 24 * z 5 (7 / 10)^4 <
          ((2237 : ℝ) / 1000) / 24 * (187 / 200)^4 := by gcongr
      _ < 9 / 125 := by norm_num

theorem certificate : (76557 : ℤ)^2 - 5 * 34235^2 = 798124 := by norm_num

end Cube624
