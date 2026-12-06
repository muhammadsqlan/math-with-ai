import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Set Finset
open scoped BigOperators Topology
namespace Luck752
def Rec (a : ℝ) (z : ℕ → ℝ) : Prop :=
  z 1 = a ∧ ∀ n : ℕ, 2 ≤ n →
    z n = ∑ k ∈ Finset.Ico 1 n, z k ^ 2 * z (n-k) ^ 2

noncomputable def E (z : ℕ → ℝ) (n : ℕ) : ℝ := -Real.log (z n) / (n : ℝ)^2

private theorem zpos {a : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a) :
    ∀ n, 0 < n → 0 < z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 1
    · simpa [h, r.1] using ha
    · have hn2 : 2 ≤ n := by omega
      rw [r.2 n hn2]
      apply Finset.sum_pos
      · intro k hk
        obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
        have pk := ih k h2 (by omega)
        have pl := ih (n-k) (by omega) (by omega)
        positivity
      · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn2⟩⟩

private def Q (j : ℕ) (x : ℝ) : ℝ := 3*(2:ℝ)^j*x - 2*((2:ℝ)^j)^2

private theorem q_one (j : ℕ) : Q j 1 ≤ 1 := by
  have h : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*(2:ℝ)^j-1 by linarith)]

private theorem q_split (j : ℕ) {x y : ℝ} (h : 2 ≤ x+y) :
    Q j (x+y) ≤ 2*(Q (j-1) x + Q (j-1) y) := by
  cases j with
  | zero => simp [Q]; linarith
  | succ j => simp only [Nat.succ_sub_one, Q, pow_succ]; linarith

private noncomputable def B (t : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-Real.log 2 * x - t * Q j x)

private theorem pair_bound {t x y : ℝ} (ht : 0 ≤ t) (j : ℕ) (h : 2 ≤ x+y) :
    (B t (j-1) x)^2 * (B t (j-1) y)^2 ≤
      Real.exp (-Real.log 2 * (x+y)) * B t j (x+y) := by
  simp only [B, sq, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (q_split j h) ht]

private theorem count_bound (n : ℕ) :
    ((n-1 : ℕ) : ℝ) * Real.exp (-Real.log 2 * n) ≤ 1 := by
  rw [show -Real.log 2 * (n:ℝ) = -((n:ℝ)*Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
      ← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast (le_trans (Nat.sub_le n 1) (Nat.lt_two_pow_self (n := n)).le)

private theorem envelope {a t : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a)
    (ht : 0 ≤ t) (hid : a = Real.exp (-Real.log 2 - t)) :
    ∀ n, 0 < n → ∀ j, z n ≤ B t j n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn j
    by_cases h : n = 1
    · subst n
      rw [r.1, hid]
      simp only [Nat.cast_one, B, mul_one, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (q_one j) ht]
    · have hn2 : 2 ≤ n := by omega
      calc
        z n = ∑ k ∈ Finset.Ico 1 n, z k ^ 2 * z (n-k) ^ 2 := r.2 n hn2
        _ ≤ ∑ _k ∈ Finset.Ico 1 n, Real.exp (-Real.log 2 * n) * B t j n := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
          have hxy : (k:ℝ) + ((n-k:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast Nat.add_sub_of_le h2.le
          have hsum : (2:ℝ) ≤ (k:ℝ) + ((n-k:ℕ):ℝ) := by rw [hxy]; exact_mod_cast hn2
          calc
            _ ≤ (B t (j-1) k)^2 * (B t (j-1) (n-k:ℕ))^2 :=
              mul_le_mul
                (pow_le_pow_left₀ (zpos r ha k (by omega)).le (ih k h2 (by omega) (j-1)) 2)
                (pow_le_pow_left₀ (zpos r ha (n-k) (by omega)).le
                  (ih (n-k) (by omega) (by omega) (j-1)) 2)
                (sq_nonneg _) (sq_nonneg _)
            _ ≤ _ := by simpa only [hxy] using pair_bound ht j hsum
        _ = ((n-1:ℕ):ℝ) * (Real.exp (-Real.log 2 * n) * B t j n) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ B t j n := by
          rw [← mul_assoc]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (count_bound n)
            (show 0 ≤ B t j n from (Real.exp_pos _).le)

private theorem double_step {a : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) : E z (2*n) ≤ E z n := by
  have hh : z n ^ 4 ≤ z (2*n) := by
    rw [r.2 (2*n) (by omega)]
    calc
      z n ^ 4 = z n ^ 2 * z (2*n-n)^2 := by rw [show 2*n-n=n by omega]; ring
      _ ≤ _ := Finset.single_le_sum (f := fun k => z k ^ 2 * z (2*n-k)^2)
        (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_Ico.mpr (show 1 ≤ n ∧ n < 2*n by omega))
  have H := Real.log_le_log (pow_pos (zpos r ha n hn) 4) hh
  rw [Real.log_pow] at H
  norm_num only [Nat.cast_ofNat] at H
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  unfold E
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (sq_nonneg (n:ℝ))]

private theorem ray_anti {a : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a)
    (d : ℕ) (hd : 0 < d) : Antitone (fun m : ℕ => E z (d*2^m)) := by
  apply antitone_nat_of_succ_le
  intro m
  change E z (d*2^(m+1)) ≤ E z (d*2^m)
  rw [show d*2^(m+1) = 2*(d*2^m) by rw [pow_succ]; ring]
  exact double_step r ha (by positivity)

private theorem lower_log {a t : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a)
    (ht : 0 ≤ t) (hid : a = Real.exp (-Real.log 2 - t))
    (n : ℕ) (hn : 0 < n) (j : ℕ) : t * Q j n ≤ -Real.log (z n) := by
  have H := Real.log_le_log (zpos r ha n hn) (envelope r ha ht hid n hn j)
  rw [B, Real.log_exp] at H
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn' : (0:ℝ) ≤ n := by positivity
  linarith [mul_nonneg h2.le hn']

theorem two_limits {a : ℝ} {z : ℕ → ℝ} (r : Rec a z) (ha : 0 < a)
    (hsmall : a < (1/2 : ℝ)^10) :
    ∃ L₁ L₃ : ℝ, Tendsto (fun m : ℕ => E z (2^m)) atTop (𝓝 L₁) ∧
      Tendsto (fun m : ℕ => E z (3*2^m)) atTop (𝓝 L₃) ∧ 0 < L₁ ∧ L₁ < L₃ := by
  let t := - Real.log a - Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have H := Real.strictMonoOn_log ha (show (0:ℝ) < (1/2:ℝ)^10 by positivity) hsmall
  rw [Real.log_pow, one_div, Real.log_inv] at H
  have ht : 9 * Real.log 2 < t := by dsimp [t]; norm_num at H; linarith
  have ht0 : 0 < t := by linarith
  have hid : a = Real.exp (-Real.log 2 - t) := by
    rw [show -Real.log 2 - t = Real.log a by dsimp [t]; ring, Real.exp_log ha]
  have lb1 (m : ℕ) : t ≤ E z (2^m) := by
    have h := lower_log r ha ht0.le hid (2^m) (by positivity) m
    apply (le_div_iff₀ (by positivity : 0 < ((2^m:ℕ):ℝ)^2)).2
    convert h using 1
    push_cast
    unfold Q
    ring
  have lb3 (m : ℕ) : (10/9:ℝ)*t ≤ E z (3*2^m) := by
    have h := lower_log r ha ht0.le hid (3*2^m) (by positivity) (m+1)
    apply (le_div_iff₀ (by positivity : 0 < ((3*2^m:ℕ):ℝ)^2)).2
    convert h using 1
    push_cast
    unfold Q
    rw [pow_succ]
    ring
  have b1 : BddBelow (Set.range (fun m : ℕ => E z (2^m))) :=
    ⟨t, by rintro _ ⟨m,rfl⟩; exact lb1 m⟩
  have b3 : BddBelow (Set.range (fun m : ℕ => E z (3*2^m))) :=
    ⟨(10/9:ℝ)*t, by rintro _ ⟨m,rfl⟩; exact lb3 m⟩
  let L₁ := ⨅ m : ℕ, E z (2^m)
  let L₃ := ⨅ m : ℕ, E z (3*2^m)
  have h1 : t ≤ L₁ := le_ciInf lb1
  have h3 : (10/9:ℝ)*t ≤ L₃ := le_ciInf lb3
  have hu : L₁ ≤ -Real.log a := by
    calc L₁ ≤ E z (2^0) := ciInf_le b1 0
         _ = -Real.log a := by simp [E, r.1]
  refine ⟨L₁, L₃, tendsto_atTop_ciInf (by simpa using ray_anti r ha 1 (by norm_num)) b1,
    tendsto_atTop_ciInf (ray_anti r ha 3 (by norm_num)) b3, lt_of_lt_of_le ht0 h1, ?_⟩
  change 9*Real.log 2 < -Real.log a - Real.log 2 at ht
  change (10/9:ℝ)*(-Real.log a - Real.log 2) ≤ L₃ at h3
  linarith

noncomputable def Z (a : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    ∑ k : (Finset.Ico 1 n : Finset ℕ), (Z a k.val)^2 * (Z a (n-k.val))^2
  else a
termination_by n
decreasing_by
  all_goals
    have hk := Finset.mem_Ico.mp k.property
    omega

theorem Z_rec (a : ℝ) : Rec a (Z a) := by
  constructor
  · rw [Z]; simp
  · intro n hn
    rw [Z, if_pos hn]
    exact Finset.sum_coe_sort (Finset.Ico 1 n) (fun k => (Z a k)^2 * (Z a (n-k))^2)

theorem registered (a : ℝ) (ha : 0 < a) (hsmall : a < (1/2 : ℝ)^10) :
    ∃ L₁ L₃ : ℝ, Tendsto (fun m : ℕ => E (Z a) (2^m)) atTop (𝓝 L₁) ∧
      Tendsto (fun m : ℕ => E (Z a) (3*2^m)) atTop (𝓝 L₃) ∧
      0 < L₁ ∧ L₁ < L₃ :=
  two_limits (Z_rec a) ha hsmall

end Luck752
#print axioms Luck752.registered
