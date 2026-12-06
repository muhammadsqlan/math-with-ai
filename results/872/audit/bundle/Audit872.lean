import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-!
# Open Math Chat 872

For a Bernoulli sample of size one and an independent binomial sample of size n,
the one-sided melded upper risk-difference bound has sharp confidence coefficient 19/20.
The final probability statements are `Audit872.probability_coverage`,
`Audit872.probability_sharp`, and `Audit872.sharp_left_limit`.
The final namespace also proves the original finite-sum specification verbatim.

Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
-/

open scoped BigOperators Interval
open Set MeasureTheory
noncomputable section
namespace Audit872

/-! Binomial masses, partial sums, and the derivative of the binomial lower tail. -/

def w (n j : ℕ) (t : ℝ) : ℝ := (n.choose j : ℝ) * t^j * (1-t)^(n-j)
def F (n a : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range (a+1), w n j t

theorem w_nonneg (n j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ w n j t := by
  obtain ⟨h0,h1⟩ := ht
  unfold w
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (sub_nonneg.mpr h1) _)

theorem F_nonneg (n a : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ F n a t :=
  Finset.sum_nonneg fun j _ => w_nonneg n j ht

theorem w_cont (n j : ℕ) : Continuous (w n j) := by unfold w; fun_prop
theorem F_cont (n a : ℕ) : Continuous (F n a) := continuous_finset_sum _ fun j _ => w_cont n j

@[simp] theorem F_self (n : ℕ) (t : ℝ) : F n n t = 1 := by
  have h := add_pow t (1-t) n
  have he : t+(1-t)=1 := by ring
  simpa only [F, w, he, one_pow, mul_comm (↑(n.choose _) : ℝ), mul_assoc] using h.symm

theorem F_mono_index (n : ℕ) {a b : ℕ} (hab : a ≤ b) {t : ℝ}
    (ht : t ∈ Icc 0 1) : F n a t ≤ F n b t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun j _ _ => w_nonneg n j ht)

theorem F_le_one {n a : ℕ} (ha : a ≤ n) {t : ℝ} (ht : t ∈ Icc 0 1) : F n a t ≤ 1 := by
  simpa using F_mono_index n ha ht

theorem F_deriv {N a : ℕ} (ha : a ≤ N) (t : ℝ) :
    HasDerivAt (F (N+1) a) (-((N+1:ℕ):ℝ)*w N a t) t := by
  have hc : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  induction a with
  | zero =>
    rw [show F (N+1) 0 = (fun s : ℝ => (1-s)^(N+1)) by funext s; simp [F,w] ]
    convert hc.pow (N+1) using 1
    simp [w]
    ring
  | succ k ih =>
    have hN : k+1 ≤ N := ha
    have e1 : N+1-(k+1) = (N-(k+1))+1 := by omega
    have e2 : N-k = (N-(k+1))+1 := by omega
    have c1 : ((N+1:ℕ):ℝ)*(N.choose k:ℝ) =
        ((N+1).choose (k+1):ℝ)*((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_mul_choose_eq N k
    have c2 : (N.choose (k+1):ℝ)*((N+1:ℕ):ℝ) =
        ((N+1).choose (k+1):ℝ)*((N+1-(k+1):ℕ):ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq N (k+1)
    have hd := (((hasDerivAt_id t).pow (k+1)).const_mul (((N+1).choose (k+1)):ℝ)).mul
      (hc.pow (N+1-(k+1)))
    rw [show F (N+1) (k+1) = (fun s => F (N+1) k s + w (N+1) (k+1) s) by
      funext s; exact Finset.sum_range_succ _ _]
    apply ((ih (by omega)).add hd).congr_deriv
    simp only [w, Nat.add_sub_cancel, id_eq, e1, e2, Nat.cast_add, Nat.cast_one,
      pow_succ, neg_one_mul] at c1 c2 ⊢
    linear_combination -t^k * (1-t)^(N-(k+1))*(1-t)*c1 +
      t^k*t*(1-t)^(N-(k+1))*c2

/-! Finite binomial expectations. A quartic minorant of the indicator of the negative half-line gives the one-sided moment bound. -/

def E (n : ℕ) (t : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), w n j t * f j

theorem E_succ (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    E (n+1) t f = (1-t)*E n t f + t*E n t (fun k => f (k+1)) := by
  unfold E w
  rw [show (∑ j ∈ Finset.range (n+1+1),
      ((n+1).choose j : ℝ) * t^j*(1-t)^(n+1-j)*f j) =
      ∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℝ) * (t^j*(1-t)^(n+1-j)*f j) by
        apply Finset.sum_congr rfl; intros; ring]
  rw [Finset.sum_choose_succ_mul (fun i j => t^i*(1-t)^j*f i) n,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n+1-j = n-j+1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

def M (n : ℕ) (t c : ℝ) (k : ℕ) := E n t fun j => ((j:ℝ)-c)^k
def v (n : ℕ) (t : ℝ) := (n:ℝ)*t*(1-t)

theorem M_succ (n : ℕ) (t c : ℝ) (k : ℕ) :
    M (n+1) t c k = (1-t)*M n t c k + t*M n t (c-1) k := by
  unfold M; rw [E_succ]
  congr 3
  funext j
  push_cast
  ring

theorem M_one (n : ℕ) (t c : ℝ) : M n t c 1 = n*t-c := by
  induction n generalizing c with
  | zero => simp [M,E,w]
  | succ n ih => rw [M_succ, ih, ih]; push_cast; ring

theorem M_two (n : ℕ) (t c : ℝ) : M n t c 2 = (n*t-c)^2+v n t := by
  induction n generalizing c with
  | zero => simp [M,E,w,v]
  | succ n ih => rw [M_succ, ih, ih]; unfold v; push_cast; ring

theorem M_four (n : ℕ) (t c : ℝ) : M n t c 4 =
    (n*t-c)^4 + 6*v n t*(n*t-c)^2 + 4*v n t*(1-2*t)*(n*t-c)
    + 3*(v n t)^2 + v n t*(1-6*t*(1-t)) := by
  induction n generalizing c with
  | zero => simp [M,E,w,v]
  | succ n ih => rw [M_succ, ih, ih]; unfold v; push_cast; ring

theorem minorant (z : ℝ) :
    2*z^2-z^4-2*z ≤ 4*(if z < 0 then 1 else 0 : ℝ) := by
  split_ifs with h
  · have h' : 0 ≤ (-z)*(-z+2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (-z-1)) h', sq_nonneg (-z-2)]
  · have h' : 0 ≤ z*(z+2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (z-1)) h', sq_nonneg z]

def below (a j : ℕ) : ℝ := if j < a then 1 else 0

theorem E_mono (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) {f g : ℕ → ℝ}
    (h : ∀ j, f j ≤ g j) : E n t f ≤ E n t g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (w_nonneg n j ht)

theorem moment_bound (N a : ℕ) {r : ℝ} (hr : r ∈ Icc 0 1) (hmean : N*r = a)
    (hv : 1/2 ≤ v N r) : 1/20 ≤ E N r (below a) := by
  let K := Real.sqrt (5*v N r)
  have hK : 0 < K := Real.sqrt_pos.2 (by linarith)
  have hK2 : K^2 = 5*v N r := Real.sq_sqrt (by linarith)
  have hpoint (j : ℕ) : 2*K^2*((j:ℝ)-a)^2-((j:ℝ)-a)^4-2*K^3*((j:ℝ)-a)
      ≤ 4*K^4*below a j := by
    have h := minorant (((j:ℝ)-a)/K)
    have hiff : ((j:ℝ)-a)/K < 0 ↔ j<a := by simp only [div_lt_iff₀ hK,zero_mul,sub_neg,Nat.cast_lt]
    simp only [hiff] at h
    unfold below
    convert mul_le_mul_of_nonneg_left h (pow_nonneg hK.le 4) using 1
    · field_simp [hK.ne']; ring
    · ring
  have he := E_mono N hr hpoint
  unfold E at he
  simp_rw [mul_sub, mul_left_comm (w N _ r) (2*K^2), mul_left_comm (w N _ r) (2*K^3),
    mul_left_comm (w N _ r) (4*K^4)] at he
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  have h1 := M_one N r a
  simp only [M,E,pow_one,mul_sub,Finset.sum_sub_distrib,hmean,sub_self] at h1
  rw [← mul_sub (2*K^3), h1, mul_zero, sub_zero] at he
  change 2*K^2*M N r a 2 - M N r a 4 ≤ 4*K^4*E N r (below a) at he
  rw [M_two,M_four,hmean] at he
  have hrr : 0 ≤ r*(1-r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hpos : 0 < v N r := by linarith
  have h4 : 3*(v N r)^2+v N r*(1-6*r*(1-r)) ≤ 5*(v N r)^2 := by
    nlinarith [mul_nonneg hpos.le hrr, mul_nonneg hpos.le (show 0 ≤ 2*v N r-1 by linarith)]
  rw [show K^4=(K^2)^2 by ring, hK2] at he
  by_contra! h
  nlinarith [mul_pos (sq_pos_of_pos hpos) (show 0 < 1/20-E N r (below a) by linarith)]

/-! Adding one trial compares the mode tail to the negative half of the centered binomial. The area under g computes binomial tail differences. -/

theorem E_below {a n : ℕ} (ha : a ≤ n) (t : ℝ) : E n t (below (a+1)) = F n a t := by
  classical
  have eq : (Finset.range (n+1)).filter (fun j => j < a+1) = Finset.range (a+1) := by
    ext j; simp; omega
  simp only [E,F,below,mul_ite,mul_one,mul_zero,← Finset.sum_filter,eq]

theorem after_trial (N a : ℕ) (ha : a ≤ N) {r : ℝ} (hr : r ∈ Icc 0 1) :
    E N r (below a) ≤ F (N+1) a r := by
  rw [← E_below (Nat.le_succ_of_le ha), E_succ]
  have hshift : (fun k => below (a+1) (k+1)) = below a := by funext k; simp [below]
  rw [hshift]
  have hmono : E N r (below a) ≤ E N r (below (a+1)) := by
    apply E_mono _ hr
    intro j; unfold below; split_ifs <;> first | omega | norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hmono)]

theorem mode_tail {N a : ℕ} (ha : a < N) :
    1/20 ≤ F (N+1) a ((a:ℝ)/N) := by
  by_cases h0 : a=0
  · subst a; simp [F,w]; norm_num
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have h2 : (a:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast ha
  have hr : (a:ℝ)/N ∈ Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).2 (by linarith)⟩
  apply le_trans (moment_bound N a hr (by field_simp) ?_) (after_trial _ _ ha.le hr)
  calc
    (1:ℝ)/2 ≤ (a:ℝ)*(N-a)/N := (le_div_iff₀ hN).2 (by
      nlinarith [mul_nonneg (show 0 ≤ (a:ℝ)-1 by linarith) (show 0 ≤ (N:ℝ)-a-1 by linarith)])
    _ = v N ((a:ℝ)/N) := by unfold v; field_simp

def g (N a : ℕ) (t : ℝ) : ℝ := ((N+1:ℕ):ℝ)*w N a t
theorem g_cont (N a : ℕ) : Continuous (g N a) := continuous_const.mul (w_cont N a)
theorem g_pos {N a : ℕ} (ha : a ≤ N) {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < g N a t := by
  unfold g w
  exact mul_pos (by positivity) (mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos ha)
    (pow_pos ht.1 _)) (pow_pos (sub_pos.mpr ht.2) _))

theorem area_g {N a : ℕ} (ha : a ≤ N) (s t : ℝ) :
    (∫ x in s..t, g N a x) = F (N+1) a s - F (N+1) a t := by
  have hd (x : ℝ) : HasDerivAt (fun u => -F (N+1) a u) (g N a x) x := by
    convert (F_deriv ha x).neg using 1; unfold g; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((g_cont N a).intervalIntegrable s t)
  linarith

theorem F_strict {N a : ℕ} (ha : a ≤ N) : StrictAntiOn (F (N+1) a) (Icc 0 1) := by
  intro x hx y hy hxy
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on ((g_cont N a).intervalIntegrable x y)
    (fun z (hz : z ∈ Ioo x y) => g_pos ha ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩) hxy
  rw [area_g ha] at hi; linarith

theorem F_anti {n a : ℕ} (ha : a ≤ n) : AntitoneOn (F n a) (Icc 0 1) := by
  rcases ha.eq_or_lt with rfl | h
  · intro x _ y _ _; simp
  · cases n with
    | zero => omega
    | succ N => exact (F_strict (Nat.lt_succ_iff.mp h)).antitoneOn

theorem w_one {n j : ℕ} (hj : j ≤ n) : w n j 1 = if j=n then 1 else 0 := by
  by_cases h : j=n
  · subst j; simp [w]
  · simp [w,h,zero_pow (show n-j ≠ 0 by omega)]
theorem F_one {n a : ℕ} (ha : a < n) : F n a 1 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [w_one (h.trans ha.le), (h.trans_lt ha).ne]

/-! The beta density is decreasing to the right of its mode. Dividing every additional binomial summand by g gives an increasing function. -/

def dw (N a : ℕ) (t : ℝ) : ℝ := (N.choose a : ℝ) *
  ((a:ℝ)*t^(a-1)*(1-t)^(N-a) - t^a*((N-a:ℕ):ℝ)*(1-t)^(N-a-1))
theorem dw_cont (N a : ℕ) : Continuous (dw N a) := by unfold dw; fun_prop
theorem w_deriv (N a : ℕ) (t : ℝ) : HasDerivAt (w N a) (dw N a t) t := by
  have hc : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
  have hd := (((hasDerivAt_id t).pow a).mul (hc.pow (N-a))).const_mul (N.choose a:ℝ)
  convert hd using 1
  · funext s; simp only [w,id_eq]; ring
  · simp only [dw,id_eq]; ring

theorem pow_rule (x : ℝ) (k : ℕ) : x * ((k:ℝ)*x^(k-1)) = k*x^k := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

theorem dw_identity {N a : ℕ} (ha : a ≤ N) (t : ℝ) :
    (t*(1-t))*dw N a t = ((a:ℝ)-N*t)*w N a t := by
  have h₁ := pow_rule t a
  have h₂ := pow_rule (1-t) (N-a)
  unfold dw w
  rw [Nat.cast_sub ha] at h₂ ⊢
  linear_combination (N.choose a:ℝ)*(1-t)^(N-a)*(1-t)*h₁ -
    (N.choose a:ℝ)*t^a*t*h₂

theorem g_after_mode {N a : ℕ} (ha : a < N) :
    AntitoneOn (g N a) (Icc ((a:ℝ)/N) 1) := by
  intro x hx y hy hxy
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hleft : 0 ≤ (a:ℝ)/N := div_nonneg (Nat.cast_nonneg a) hn.le
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hxy
    ((dw_cont N a).intervalIntegrable x y) (intervalIntegrable_const (c:=(0:ℝ)))
    (fun t (ht : t ∈ Ioo x y) => by
      have hpos : 0 < t*(1-t) := mul_pos ((hleft.trans hx.1).trans_lt ht.1)
        (sub_pos.mpr (ht.2.trans_le hy.2))
      have hmode := (div_le_iff₀ hn).1 (hx.1.trans ht.1.le)
      have hid := dw_identity ha.le t
      have hw := w_nonneg N a ⟨(hleft.trans hx.1).trans ht.1.le,ht.2.le.trans hy.2⟩
      exact nonpos_of_mul_nonpos_right (hid.trans_le (mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith) hw)) hpos)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => w_deriv N a t)
    ((dw_cont N a).intervalIntegrable x y)] at h
  simp only [intervalIntegral.integral_const,smul_zero] at h
  exact mul_le_mul_of_nonneg_left (by linarith : w N a y ≤ w N a x) (Nat.cast_nonneg _)

theorem mode_le {N a : ℕ} (ha : a < N) {d : ℝ} (hd : d ∈ Icc 0 1)
    (hcal : F (N+1) a d ≤ 1/20) : (a:ℝ)/N ≤ d := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : (a:ℝ)/N ∈ Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_iff₀ hn).2 (by simpa using (Nat.cast_le.mpr ha.le : (a:ℝ)≤N))⟩
  by_contra! h
  have hs := F_strict ha.le hd hr h
  linarith [mode_tail ha]

theorem ratio_term {N a j : ℕ} (ha : a ≤ N) (hj : a < j) (hjn : j ≤ N+1)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    w (N+1) j t / g N a t =
    (((N+1).choose j:ℝ)/(((N+1:ℕ):ℝ)*(N.choose a:ℝ))) * t * (t/(1-t))^(j-(a+1)) := by
  let m := j-(a+1)
  let l := N+1-j
  have ej : j=a+1+m := by dsimp [m]; omega
  have eN : N-a=l+m := by dsimp [l,m]; omega
  have hc : (N.choose a:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have hn : ((N+1:ℕ):ℝ) ≠ 0 := by positivity
  have hu : 1-t ≠ 0 := (sub_pos.mpr ht.2).ne'
  unfold w g
  change (↑((N+1).choose j)*t^j*(1-t)^l) /
      (↑(N+1)* (↑(N.choose a)*t^a*(1-t)^(N-a))) = _ * t * (t/(1-t))^m
  rw [show t^j=t^a*t*t^m by conv_lhs => rw [ej,pow_add,pow_succ], eN,pow_add,div_pow]
  field_simp [ht.1.ne',hu,hc,hn]
  ring

theorem ratio_mono {N a b : ℕ} (ha : a ≤ N) (hab : a ≤ b) (hb : b ≤ N+1) :
    MonotoneOn (fun t => (F (N+1) b t-F (N+1) a t)/g N a t) (Ioo 0 1) := by
  intro s hs t ht hst
  have eq (z : ℝ) : (F (N+1) b z-F (N+1) a z)/g N a z =
      ∑ j ∈ Finset.Ico (a+1) (b+1), w (N+1) j z / g N a z := by
    rw [← Finset.sum_div,Finset.sum_Ico_eq_sub _ (by omega)]; rfl
  dsimp only
  rw [eq s,eq t]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj
  have hjn : j ≤ N+1 := by omega
  rw [ratio_term ha hlo hjn hs,ratio_term ha hlo hjn ht]
  have hc : 0 ≤ (((N+1).choose j:ℝ)/(((N+1:ℕ):ℝ)*(N.choose a:ℝ))) := by positivity
  have hs0 : 0 ≤ s/(1-s) := div_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)
  have hst' : s/(1-s) ≤ t/(1-t) := (div_le_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)).2 (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hst hc) (pow_le_pow_left₀ hs0 hst' _)
    (pow_nonneg hs0 _) (mul_nonneg hc ht.1.le)

/-! Strict auxiliary survival functions and lower-CDF quantiles, including the jump at one. -/

def S (n y : ℕ) (t : ℝ) := if t < 0 then 1 else if 1 ≤ t then 0 else F n y t
def T (n y : ℕ) (t : ℝ) := ∫ s in t..t+1, S n y s
def quant (f : ℝ → ℝ) := sInf {t : ℝ | f t ≤ 1/20}
def U (n y : ℕ) (x : Bool) := quant (if x then T n y else S n y)

theorem S_nonneg (n y : ℕ) (t : ℝ) : 0 ≤ S n y t := by
  unfold S; split_ifs with h k
  · norm_num
  · rfl
  · exact F_nonneg _ _ ⟨le_of_not_gt h,le_of_not_ge k⟩
theorem S_le_one {n y : ℕ} (hy : y ≤ n) (t : ℝ) : S n y t ≤ 1 := by
  unfold S; split_ifs with h k
  · rfl
  · norm_num
  · exact F_le_one hy ⟨le_of_not_gt h,le_of_not_ge k⟩
theorem S_anti {n y : ℕ} (hy : y ≤ n) : Antitone (S n y) := by
  intro x z hxz
  by_cases hx : x<0
  · simpa [S,hx] using S_le_one hy z
  by_cases hz : 1≤z
  · have hz' : ¬z<0 := by linarith
    simpa [S,hz,hz'] using S_nonneg n y x
  have hx' : ¬1≤x := by linarith
  have hz' : ¬z<0 := by linarith
  simpa [S,hx,hz,hx',hz'] using
    F_anti hy (show x ∈ Icc 0 1 from ⟨by linarith,by linarith⟩)
      (show z ∈ Icc 0 1 from ⟨by linarith,by linarith⟩) hxz

theorem T_anti {n y : ℕ} (hy : y ≤ n) : Antitone (T n y) := by
  have hs := S_anti hy
  have shift (r : ℝ) : Antitone (fun s => S n y (r+s)) := fun _ _ h => hs (by linarith)
  have eq (r : ℝ) : T n y r = ∫ s in (0:ℝ)..1, S n y (r+s) := by
    simp [T]
  intro x z hxz; rw [eq x,eq z]
  exact intervalIntegral.integral_mono_on zero_le_one (shift z).intervalIntegrable
    (shift x).intervalIntegrable fun s _ => hs (by linarith)

theorem int_eq_open {x z : ℝ} (hxz : x ≤ z) {f h : ℝ → ℝ}
    (hf : IntervalIntegrable f volume x z) (hh : IntervalIntegrable h volume x z)
    (he : ∀ t ∈ Ioo x z, f t=h t) :
    (∫ t in x..z, f t) = ∫ t in x..z, h t :=
  le_antisymm (intervalIntegral.integral_mono_on_of_le_Ioo hxz hf hh (fun t ht => (he t ht).le))
    (intervalIntegral.integral_mono_on_of_le_Ioo hxz hh hf (fun t ht => (he t ht).ge))

theorem T_pos_arg {n y : ℕ} (hy : y ≤ n) {d : ℝ} (hd : d ∈ Icc 0 1) :
    T n y d = ∫ t in d..1, F n y t := by
  have hs := S_anti hy
  rw [T, ← intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (a:=d) (b:=1)) (hs.intervalIntegrable (b:=d+1))]
  have he := int_eq_open hd.2 hs.intervalIntegrable ((F_cont n y).intervalIntegrable d 1)
    (fun t (ht : t ∈ Ioo d 1) => by simp [S,not_lt.mpr (hd.1.trans ht.1.le),not_le.mpr ht.2])
  have hright : (∫ t in (1:ℝ)..d+1, S n y t) = ∫ _ in (1:ℝ)..d+1, (0:ℝ) :=
    int_eq_open (by linarith [hd.1]) hs.intervalIntegrable intervalIntegrable_const
    (fun t ht => by simp [S,show ¬t<0 by linarith [ht.1],ht.1.le])
  simp [he,hright]

theorem T_low (n y : ℕ) : T n y (-2) = 1 := by
  have eq : (∫ t in (-2:ℝ)..-2+1, S n y t) = ∫ _ in (-2:ℝ)..-2+1, (1:ℝ) := by
    exact intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; simp [S,show x<0 by linarith [hx.2] ])
  simp [T,eq]

theorem T_high (n y : ℕ) : T n y 1 = 0 := by
  have eq : (∫ t in (1:ℝ)..1+1, S n y t) = ∫ _ in (1:ℝ)..1+1, (0:ℝ) := by
    exact intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; simp [S,show ¬x<0 by linarith [hx.1],hx.1])
  simp [T,eq]

theorem quant_cal {f : ℝ → ℝ} (hf : Antitone f) (hlo : f (-2)=1)
    (hhi : f 1=0) {d : ℝ} (hd : quant f < d) : f d ≤ 1/20 := by
  have hb : BddBelow {s : ℝ | f s ≤ 1/20} := by
    refine ⟨-2, fun s hs => ?_⟩
    by_contra! h; have h' := hf h.le; change f s ≤ 1/20 at hs; linarith
  have hne : ({s : ℝ | f s ≤ 1/20}).Nonempty := ⟨1,by simp [hhi]⟩
  obtain ⟨s,hs,hsd⟩ := (csInf_lt_iff hb hne).mp hd
  exact (hf hsd.le).trans hs

theorem U0_cal {n y : ℕ} (hy : y ≤ n) {d : ℝ} (h : U n y false < d) : S n y d ≤ 1/20 :=
  quant_cal (S_anti hy) (by norm_num [S]) (by norm_num [S]) h
theorem U1_cal {n y : ℕ} (hy : y ≤ n) {d : ℝ} (h : U n y true < d) : T n y d ≤ 1/20 :=
  quant_cal (T_anti hy) (T_low n y) (T_high n y) h

theorem empty_row_bound {n b : ℕ} (hb : b ≤ n) {p q : ℝ} (hp : p ∈ Icc 0 1)
    (hq : q ∈ Ico 0 1) : p*F n b q ≤ T n b (q-p) := by
  have hs := S_anti hb
  have hleft := intervalIntegral.integral_mono_on (μ:=volume) (show q-p≤q by linarith [hp.1])
    (intervalIntegrable_const (c:=S n b q)) hs.intervalIntegrable
    (fun t (ht : t ∈ Icc (q-p) q) => hs ht.2)
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at hleft
  have hright := intervalIntegral.integral_nonneg_of_forall (μ:=volume)
    (show q≤q-p+1 by linarith [hp.2]) (S_nonneg n b)
  rw [T, ← intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (a:=q-p) (b:=q)) (hs.intervalIntegrable (b:=q-p+1))]
  rw [show S n b q = F n b q by simp [S,not_lt.mpr hq.1,not_le.mpr hq.2] ] at hleft
  linarith

/-! Quantile endpoints, the boundary failure row, and a bound from the largest failing count in each row. -/

theorem F_zero (n a : ℕ) : F n a 0 = 1 := by
  unfold F
  rw [Finset.sum_eq_single 0]
  · simp [w]
  · intro j _ hj; simp [w,zero_pow hj]
  · simp

theorem quant_eq {f : ℝ → ℝ} {u : ℝ} (hu : f u ≤ 1/20) (hl : ∀ t<u, 1/20 < f t) :
    quant f = u := by
  let A := {t : ℝ | f t ≤ 1/20}
  have hlow : u ∈ lowerBounds A := by
    intro t ht
    exact le_of_not_gt (fun h => (not_lt_of_ge ht) (hl _ h))
  exact le_antisymm (csInf_le ⟨u,hlow⟩ (show u ∈ A from hu)) (le_csInf ⟨u,hu⟩ hlow)

theorem U_top_zero (n : ℕ) : U n n false = 1 := by
  apply quant_eq (f:=S n n)
  · norm_num [S]
  · intro t ht; simp [S,not_le.mpr ht]; norm_num

theorem U_top_one (n : ℕ) : U n n true = 19/20 := by
  have h (u : ℝ) (hu : u ∈ Icc 0 1) : T n n u = 1-u := by
    rw [T_pos_arg (le_refl n) hu]; simp
  apply quant_eq (f:=T n n)
  · rw [h _ (by constructor <;> norm_num)]; norm_num
  · intro t ht
    by_cases ht' : 0≤t
    · rw [h t ⟨ht', by linarith⟩]; linarith
    · have hle := T_anti (le_refl n) (le_of_not_ge ht')
      rw [h 0 ⟨le_rfl,zero_le_one⟩] at hle; linarith

def bad (n : ℕ) (p q : ℝ) (x : Bool) : Finset ℕ :=
  (Finset.range (n+1)).filter fun y => U n y x < q-p
def row (n : ℕ) (p q : ℝ) (x : Bool) := ∑ y ∈ bad n p q x, w n y q
def risk (n : ℕ) (p q : ℝ) := (1-p)*row n p q false+p*row n p q true

theorem risk_one (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    risk n p 1 = if p<1/20 then p else 0 := by
  have row1 (x : Bool) : row n p 1 x = if U n n x < 1-p then 1 else 0 := by
    unfold row bad
    rw [Finset.sum_filter,Finset.sum_eq_single n]
    · simp [w]
    · intro j hj hjn
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [w_one hj',hjn]
    · simp
  rw [risk,row1,row1,U_top_zero,U_top_one]
  have hn : ¬ (1:ℝ)<1-p := by linarith [hp.1]
  have he : (19:ℝ)/20 < 1-p ↔ p<1/20 := by constructor <;> intro h <;> linarith
  simp [hn,he]

theorem row_max {n : ℕ} {p q : ℝ} {x : Bool} (hq : q ∈ Icc 0 1)
    (hne : (bad n p q x).Nonempty) :
    ∃ a ≤ n, U n a x < q-p ∧ row n p q x ≤ F n a q := by
  let s := bad n p q x
  let a := s.max' hne
  have hm : a ∈ s := Finset.max'_mem _ _
  obtain ⟨ha,hu⟩ := Finset.mem_filter.mp hm
  refine ⟨a,Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),hu,?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.le_max' s j hj))
  · exact fun j _ _ => w_nonneg n j hq

theorem calA_data {n a : ℕ} (ha : a ≤ n) {q p : ℝ} (hp : 0 ≤ p) (hq : q<1)
    (hu : U n a false < q-p) : 0<q-p ∧ a<n ∧ F n a (q-p) ≤ 1/20 := by
  have hc := U0_cal ha hu
  have hd1 : ¬1≤q-p := by linarith
  have hd : 0<q-p := by
    by_contra! hd
    have h := S_anti ha hd
    rw [show S n a 0=1 by norm_num [S,F_zero] ] at h
    linarith
  simp only [S,if_neg (not_lt.mpr hd.le),if_neg hd1] at hc
  refine ⟨hd,lt_of_le_of_ne ha ?_,hc⟩
  rintro rfl; rw [F_self] at hc; norm_num at hc

/-! The two calibrated inequalities control every possible mixture of the two failure rows. -/

theorem F_before_top (N : ℕ) (t : ℝ) : F (N+1) N t = 1-t^(N+1) := by
  have h := F_self (N+1) t
  unfold F at h ⊢; rw [Finset.sum_range_succ] at h
  simp only [w,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,mul_one] at h ⊢
  linarith

theorem positive_mix {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N+1) {d q : ℝ}
    (hd : 0 < d) (hdq : d ≤ q) (hq : q < 1) (calA : F (N+1) a d ≤ 1/20)
    (calB : (∫ t in d..1, F (N+1) b t) ≤ 1/20) :
    (1-(q-d))*F (N+1) a q + (q-d)*F (N+1) b q ≤ 1/20 := by
  have hd' : d ∈ Icc 0 1 := ⟨hd.le,hdq.trans hq.le⟩
  have hq' : q ∈ Ioo 0 1 := ⟨hd.trans_le hdq,hq⟩
  have hA := F_anti (ha.trans (Nat.le_succ _)) hd' (Ioo_subset_Icc_self hq') hdq
  have hp : 0 ≤ q-d := sub_nonneg.mpr hdq
  by_cases hba : b ≤ a
  · have hb' := F_mono_index (N+1) hba (Ioo_subset_Icc_self hq')
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hb')]
  by_cases hat : a=N
  · subst a
    rw [F_before_top] at calA ⊢
    have hB := F_le_one hb (Ioo_subset_Icc_self hq')
    have hlarge : d ≤ (1-(q-d))*q := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hq.le)]
    have ht := mul_le_mul (pow_le_pow_left₀ hd.le hdq N) hlarge hd.le (pow_nonneg hq'.1.le N)
    rw [pow_succ] at calA ⊢
    nlinarith only [ht,calA,mul_nonneg hp (sub_nonneg.mpr hB)]
  have halt : a<N := lt_of_le_of_ne ha hat
  have hab : a ≤ b := by omega
  have hmode := mode_le halt hd' calA
  by_cases hsmall : F (N+1) b q-F (N+1) a q ≤ g N a q
  · have h := intervalIntegral.integral_mono_on (μ:=volume) hdq
      (intervalIntegrable_const (c:=g N a q)) ((g_cont N a).intervalIntegrable d q)
      (fun t ht => g_after_mode halt ⟨hmode.trans ht.1,ht.2.trans hq.le⟩
        ⟨hmode.trans hdq,hq.le⟩ ht.2)
    rw [area_g ha] at h
    simp only [intervalIntegral.integral_const,smul_eq_mul] at h
    nlinarith only [h,calA,mul_nonneg hp (sub_nonneg.mpr hsmall)]
  · have hright := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hq.le
      ((g_cont N a).intervalIntegrable q 1) ((F_cont (N+1) b).intervalIntegrable q 1)
      (fun t (ht : t ∈ Ioo q 1) => by
        have ht' : t ∈ Ioo 0 1 := ⟨hq'.1.trans ht.1,ht.2⟩
        have hratio := ratio_mono ha hab hb hq' ht' ht.1.le
        have hqratio : 1 ≤ (F (N+1) b q-F (N+1) a q)/g N a q :=
          (le_div_iff₀ (g_pos ha hq')).2 (by linarith)
        have hmul := (le_div_iff₀ (g_pos ha ht')).1 (hqratio.trans hratio)
        linarith [F_nonneg (N+1) a (Ioo_subset_Icc_self ht')])
    have hleft := intervalIntegral.integral_mono_on (μ:=volume) hdq
      (intervalIntegrable_const (c:=F (N+1) b q)) ((F_cont (N+1) b).intervalIntegrable d q)
      (fun t ht => F_anti hb ⟨hd.le.trans ht.1,ht.2.trans hq.le⟩ (Ioo_subset_Icc_self hq') ht.2)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hleft
    rw [area_g ha,F_one (Nat.lt_succ_of_le ha),sub_zero] at hright
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((F_cont (N+1) b).intervalIntegrable d q) ((F_cont (N+1) b).intervalIntegrable q 1)] at calB
    nlinarith only [calB,hleft,hright,mul_nonneg hp (F_nonneg (N+1) a (Ioo_subset_Icc_self hq'))]

/-! Assembling all data rows, proving uniform coverage, and exhibiting the sharp infimum. -/

theorem risk_le {n : ℕ} (hn : 0<n) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    risk n p q ≤ 1/20 := by
  rcases n with _ | N
  · omega
  by_cases htop : q=1
  · subst q; rw [risk_one _ hp]; split_ifs with h
    · exact h.le
    · norm_num
  have hq' : q<1 := lt_of_le_of_ne hq.2 htop
  have h0 := sub_nonneg.mpr hp.2
  by_cases ha : (bad (N+1) p q false).Nonempty
  · obtain ⟨a,han,hu,hrow⟩ := row_max hq ha
    obtain ⟨hd,hat,hcal⟩ := calA_data han hp.1 hq' hu
    have hdq : q-p≤q := sub_le_self _ hp.1
    have hdi : q-p ∈ Icc 0 1 := ⟨hd.le,hdq.trans hq.2⟩
    have hrow' := mul_le_mul_of_nonneg_left hrow h0
    by_cases hb : (bad (N+1) p q true).Nonempty
    · obtain ⟨b,hbn,hu',hrowb⟩ := row_max hq hb
      have hcb := U1_cal hbn hu'
      rw [T_pos_arg hbn hdi] at hcb
      have hmix := positive_mix (Nat.lt_succ_iff.mp hat) hbn hd hdq hq' hcal hcb
      rw [sub_sub_cancel] at hmix
      exact (add_le_add hrow' (mul_le_mul_of_nonneg_left hrowb hp.1)).trans hmix
    · have he := Finset.not_nonempty_iff_eq_empty.mp hb
      simp only [risk,row,he,Finset.sum_empty,mul_zero,add_zero]
      change (1-p)*row (N+1) p q false ≤ 1/20
      have hAq := F_anti han hdi hq hdq
      nlinarith only [hrow',hAq,hcal,mul_nonneg hp.1 (F_nonneg (N+1) a hq)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp ha
    have hr0 : row (N+1) p q false = 0 := by simp [row,he]
    simp only [risk,hr0,mul_zero,zero_add]
    by_cases hb : (bad (N+1) p q true).Nonempty
    · obtain ⟨b,hbn,hu,hrowb⟩ := row_max hq hb
      exact (mul_le_mul_of_nonneg_left hrowb hp.1).trans
        ((empty_row_bound hbn hp ⟨hq.1,hq'⟩).trans (U1_cal hbn hu))
    · simp [row,Finset.not_nonempty_iff_eq_empty.mp hb]

theorem risk_sum (n : ℕ) (p q : ℝ) : risk n p q =
    ∑ y ∈ Finset.range (n+1), w n y q *
      ((if U n y false < q-p then 1-p else 0) + (if U n y true < q-p then p else 0)) := by
  unfold risk row bad
  rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

def coverages (n : ℕ) : Set ℝ :=
  {c | ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1, c=1-risk n p q}

theorem sharp_infimum {n : ℕ} (hn : 0<n) : sInf (coverages n)=19/20 := by
  have hnon : (coverages n).Nonempty :=
    ⟨1-risk n 0 1, 0, ⟨le_rfl,zero_le_one⟩, 1, ⟨zero_le_one,le_rfl⟩, rfl⟩
  apply IsGLB.csInf_eq _ hnon
  constructor
  · rintro c ⟨p,hp,q,hq,rfl⟩; linarith [risk_le hn hp hq]
  · intro c hc
    by_contra! h
    let m := max 0 (1-c)
    let p := (m+1/20)/2
    have hm : m<1/20 := max_lt (by norm_num) (by linarith)
    have hm0 : 0≤m := le_max_left _ _
    have hp0 : 0≤p := by dsimp [p]; linarith
    have hp1 : p<1/20 := by dsimp [p]; linarith
    have hpc : 1-c<p := by dsimp [p]; linarith [show 1-c≤m from le_max_right _ _]
    have hp : p ∈ Icc 0 1 := ⟨hp0,by linarith⟩
    have hb := hc (show 1-risk n p 1 ∈ coverages n from ⟨p,hp,1,⟨zero_le_one,le_rfl⟩,rfl⟩)
    rw [risk_one n hp,if_pos hp1] at hb; linarith

/-! The solver's antiderivative equals the integral of the survival function for every real argument, including both endpoints. -/

def J (n y : ℕ) (t : ℝ) := (∑ j ∈ Finset.range (y+1), F (n+1) j t)/((n:ℝ)+1)
def H (n y : ℕ) (t : ℝ) := if t<0 then ((y:ℝ)+1)/((n:ℝ)+1)-t
  else if 1≤t then 0 else J n y t

theorem J_deriv {n y : ℕ} (hy : y ≤ n) (t : ℝ) :
    HasDerivAt (J n y) (-F n y t) t := by
  have h := HasDerivAt.sum (u:=Finset.range (y+1)) (fun j hj =>
    F_deriv (show j ≤ n from (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hy) t)
  have hn : (n:ℝ)+1≠0 := by positivity
  convert h.div_const ((n:ℝ)+1) using 1
  unfold F
  rw [← Finset.mul_sum]
  push_cast
  field_simp
  ring

theorem J_area {n y : ℕ} (hy : y ≤ n) (d : ℝ) :
    J n y d = ∫ t in d..1, F n y t := by
  have he : J n y 1 = 0 := by
    unfold J
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      apply F_one; have h := Finset.mem_range.mp hj; omega
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -J n y t) (f':=F n y) (a:=d) (b:=1)
    (fun t _ => by simpa using (J_deriv hy t).neg) ((F_cont n y).intervalIntegrable d 1)
  dsimp only at h
  rw [he] at h; linarith

theorem S_area {n y : ℕ} (hy : y ≤ n) {d : ℝ} (hd : d ∈ Icc 0 1) :
    (∫ t in d..1, S n y t) = J n y d := by
  rw [J_area hy]; exact int_eq_open hd.2 (S_anti hy).intervalIntegrable
    ((F_cont _ _).intervalIntegrable d 1) (fun t ht => by
      simp [S,not_lt.mpr (hd.1.trans ht.1.le),not_le.mpr ht.2])

theorem H_area {n y : ℕ} (hy : y ≤ n) (t : ℝ) :
    H n y t = ∫ s in t..1, S n y s := by
  have hs := S_anti hy
  by_cases ht : t<0
  · rw [H,if_pos ht, ← intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable (a:=t) (b:=0)) (hs.intervalIntegrable (b:=1)),
      S_area hy (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    have he : (∫ s in t..0, S n y s) = ∫ _ in t..0, (1:ℝ) :=
      int_eq_open ht.le hs.intervalIntegrable intervalIntegrable_const (fun s h => by simp [S,h.2])
    simp [he,J,F_zero]; ring
  by_cases ht' : 1≤t
  · rw [H,if_neg ht,if_pos ht',intervalIntegral.integral_symm]
    have he : (∫ s in (1:ℝ)..t, S n y s) = ∫ _ in (1:ℝ)..t, (0:ℝ) :=
      int_eq_open ht' hs.intervalIntegrable intervalIntegrable_const
        (fun s h => by simp [S,show ¬s<0 by linarith [h.1],h.1.le])
    simp [he]
  · rw [H,if_neg ht,if_neg ht']; exact (S_area hy ⟨le_of_not_gt ht,le_of_not_ge ht'⟩).symm

theorem uniform_tail_formula {n y : ℕ} (hy : y ≤ n) (t : ℝ) :
    T n y t = H n y t-H n y (t+1) := by
  rw [H_area hy,H_area hy,T,← intervalIntegral.integral_add_adjacent_intervals
    ((S_anti hy).intervalIntegrable (a:=t) (b:=t+1)) ((S_anti hy).intervalIntegrable (b:=1))]
  ring

/-! The integer-shape beta density and the atom at one give the exact auxiliary tails. -/

theorem beta_survival {N y : ℕ} (hy : y ≤ N) (t : ℝ) :
    S (N+1) y t = ∫ b in (0:ℝ)..1, (Ioi t).indicator (g N y) b := by
  rw [intervalIntegral.integral_of_le zero_le_one,MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi]
  by_cases ht : 1≤t
  · rw [Ioc_eq_empty (not_lt.mpr (ht.trans (le_sup_right : t≤0⊔t)))]
    simp [S,show ¬t<0 by linarith,ht]
  · have hm : 0⊔t ≤ (1:ℝ) := sup_le zero_le_one (le_of_not_ge ht)
    rw [← intervalIntegral.integral_of_le hm,area_g hy,F_one (Nat.lt_succ_of_le hy),sub_zero]
    by_cases ht' : t<0
    · simp [S,ht',sup_eq_left.mpr ht'.le,F_zero]
    · simp [S,ht',ht,sup_eq_right.mpr (le_of_not_gt ht')]

theorem beta_normalized {N y : ℕ} (hy : y ≤ N) : (∫ b in (0:ℝ)..1, g N y b)=1 := by
  rw [area_g hy,F_zero,F_one (Nat.lt_succ_of_le hy),sub_zero]

theorem beta_minus_uniform {N y : ℕ} (hy : y ≤ N) (t : ℝ) :
    T (N+1) y t = ∫ s in (0:ℝ)..1, ∫ b in (0:ℝ)..1, (Ioi (t+s)).indicator (g N y) b := by
  simp only [← beta_survival hy,intervalIntegral.integral_comp_add_left,add_zero,T]

theorem atom_survival (n : ℕ) (t : ℝ) : S n n t = if t<1 then 1 else 0 := by
  unfold S; simp only [F_self]; split_ifs <;> first | rfl | linarith

theorem atom_minus_uniform (n : ℕ) (t : ℝ) :
    T n n t = ∫ s in (0:ℝ)..1, (if t+s<1 then 1 else 0 : ℝ) := by
  have h (s : ℝ) := atom_survival n (t+s)
  simp only [← h,intervalIntegral.integral_comp_add_left,add_zero,T]

/-! The auxiliary samples use actual probability measures. The first coordinate is L, the second B. -/

def unitLaw : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

theorem unitLaw_closed : unitLaw = volume.restrict (Icc (0:ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc

theorem beta_density_factorial {N y : ℕ} (hy : y ≤ N) (t : ℝ) :
    g N y t = (((N+1).factorial:ℝ) / ((y.factorial:ℝ)*((N-y).factorial:ℝ))) *
      t^y*(1-t)^(N-y) := by
  have hc : (N.choose y:ℝ)*(y.factorial:ℝ)*((N-y).factorial:ℝ) = (N.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hy
  have hd : (y.factorial:ℝ)*((N-y).factorial:ℝ) ≠ 0 := by positivity
  unfold g w
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp
  linear_combination (((N:ℝ)+1)*t^y*(1-t)^(N-y))*hc

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw,Real.volume_Ioc]⟩

def betaLaw (N y : ℕ) : Measure ℝ :=
  unitLaw.withDensity (fun b => ENNReal.ofReal (g N y b))

theorem beta_apply (N y : ℕ) {D : Set ℝ} (hD : MeasurableSet D) :
    betaLaw N y D = ENNReal.ofReal (∫ b in (0:ℝ)..1, D.indicator (g N y) b) := by
  have hi : Integrable (D.indicator (g N y)) unitLaw :=
    ((g_cont N y).intervalIntegrable 0 1).1.indicator hD
  have hpos : 0 ≤ᵐ[unitLaw] D.indicator (g N y) := by
    filter_upwards [show ∀ᵐ b ∂unitLaw, b∈Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with b hb
    by_cases h : b∈D
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg N y ⟨hb.1.le,hb.2⟩)
    · simp [h]
  rw [betaLaw,withDensity_apply _ hD,← lintegral_indicator hD,intervalIntegral.integral_of_le zero_le_one]
  change _ = ENNReal.ofReal (∫ x, D.indicator (g N y) x ∂unitLaw)
  rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
  apply lintegral_congr
  intro b; by_cases h : b∈D <;> simp [h]

theorem beta_prob {N y : ℕ} (hy : y≤N) : IsProbabilityMeasure (betaLaw N y) := by
  constructor
  rw [beta_apply _ _ MeasurableSet.univ]; simp [beta_normalized hy]

def betaUpper : ℕ → ℕ → Measure ℝ
  | 0, _ => Measure.dirac 1
  | N+1, y => if y≤N then betaLaw N y else Measure.dirac 1

instance betaUpper_prob (n y : ℕ) : IsProbabilityMeasure (betaUpper n y) := by
  cases n with
  | zero => change IsProbabilityMeasure (Measure.dirac (1:ℝ)); infer_instance
  | succ N =>
    change IsProbabilityMeasure (if y≤N then betaLaw N y else Measure.dirac (1:ℝ))
    split_ifs with hy
    · exact beta_prob hy
    · infer_instance

theorem betaUpper_tail {n y : ℕ} (hy : y≤n) (t : ℝ) : (betaUpper n y).real (Ioi t) = S n y t := by
  have hatom (n : ℕ) : (Measure.dirac (1:ℝ)).real (Ioi t) = S n n t := by
    rw [atom_survival,measureReal_def,Measure.dirac_apply]
    by_cases h : t<1 <;> simp [Set.indicator,mem_Ioi,h]
  cases n with
  | zero => have : y=0 := by omega
            subst y; exact hatom 0
  | succ N =>
    by_cases hy' : y≤N
    · rw [betaUpper,if_pos hy',measureReal_def,beta_apply N y measurableSet_Ioi,
        ← beta_survival hy',ENNReal.toReal_ofReal (S_nonneg _ _ _)]
    · have : y=N+1 := by omega
      subst y
      simpa [betaUpper] using hatom (N+1)

def lower (x : Bool) : Measure ℝ := if x then unitLaw else Measure.dirac 0
instance lower_prob (x : Bool) : IsProbabilityMeasure (lower x) := by cases x <;> simp [lower] <;> infer_instance

def aux (n y : ℕ) (x : Bool) : Measure (ℝ × ℝ) := (lower x).prod (betaUpper n y)
instance aux_prob (n y : ℕ) (x : Bool) : IsProbabilityMeasure (aux n y x) :=
  inferInstanceAs (IsProbabilityMeasure ((lower x).prod (betaUpper n y)))

theorem aux_tail {n y : ℕ} (hy : y≤n) (x : Bool) (t : ℝ) :
    (aux n y x).real {z | t<z.2-z.1} = (if x then T n y t else S n y t) := by
  let D : Set (ℝ×ℝ) := {z | t<z.2-z.1}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
  have he (s : ℝ) : Prod.mk s ⁻¹' D = Ioi (t+s) := by
    ext b; change (t<b-s) ↔ (t+s<b); constructor <;> intro h <;> linarith
  rw [measureReal_def,aux,Measure.prod_apply hD,
    ← integral_toReal (measurable_measure_prodMk_left hD).aemeasurable
      (Filter.Eventually.of_forall fun s => measure_lt_top (betaUpper n y) _)]
  change (∫ s, (betaUpper n y).real (Prod.mk s ⁻¹' D) ∂lower x) = _
  simp_rw [he,betaUpper_tail hy]
  cases x
  · simp [lower]
  · simp only [lower,if_true,Bool.true_eq,unitLaw]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_left,add_zero]; rfl

def cdfUpper (n y : ℕ) (x : Bool) :=
  sInf {t : ℝ | 19/20 ≤ (aux n y x).real {z | z.2-z.1≤t}}

theorem cdfUpper_eq {n y : ℕ} (hy : y≤n) (x : Bool) : cdfUpper n y x = U n y x := by
  unfold cdfUpper U quant
  congr 1
  ext t
  have hD : MeasurableSet {z : ℝ×ℝ | t<z.2-z.1} :=
    measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
  have he : {z : ℝ×ℝ | z.2-z.1≤t} = {z : ℝ×ℝ | t<z.2-z.1}ᶜ := by ext z; simp
  change (19/20 ≤ (aux n y x).real {z | z.2-z.1≤t}) ↔ _
  rw [he,measureReal_compl hD,measureReal_univ_eq_one,aux_tail hy]
  cases x
  · change (19/20 ≤ 1-S n y t) ↔ S n y t ≤ 1/20
    constructor <;> intro h <;> linarith
  · change (19/20 ≤ 1-T n y t) ↔ T n y t ≤ 1/20
    constructor <;> intro h <;> linarith

/-! The observations have the product of Bernoulli and binomial probability laws. The coverage event uses the inclusive comparison and the auxiliary CDF quantile. -/

def bernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1-p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
def binomial (n : ℕ) (q : ℝ) : Measure ℕ :=
  ∑ y ∈ Finset.range (n+1), ENNReal.ofReal (w n y q) • Measure.dirac y

theorem bernoulli_prob {p : ℝ} (hp : p ∈ Icc 0 1) : IsProbabilityMeasure (bernoulli p) := by
  constructor
  simp only [bernoulli,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]; simp

open scoped Classical in
theorem binomial_apply (n : ℕ) {q : ℝ} (hq : q ∈ Icc 0 1) (D : Set ℕ) :
    binomial n q D = ENNReal.ofReal (∑ y ∈ (Finset.range (n+1)).filter (·∈D), w n y q) := by
  classical
  rw [binomial,Measure.finset_sum_apply,ENNReal.ofReal_sum_of_nonneg (fun y _ => w_nonneg n y hq),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y∈D <;> simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator_apply,h]

theorem binomial_prob (n : ℕ) {q : ℝ} (hq : q ∈ Icc 0 1) : IsProbabilityMeasure (binomial n q) := by
  constructor
  rw [binomial_apply n hq]; simp only [mem_univ,Finset.filter_const,if_true]
  change ENNReal.ofReal (F n n q)=1
  simp

def observations (n : ℕ) (p q : ℝ) : Measure (Bool×ℕ) := (bernoulli p).prod (binomial n q)
theorem observations_prob (n : ℕ) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    IsProbabilityMeasure (observations n p q) := by
  letI := bernoulli_prob hp
  letI := binomial_prob n hq
  exact inferInstanceAs (IsProbabilityMeasure ((bernoulli p).prod (binomial n q)))

def confidence (n : ℕ) (p q : ℝ) :=
  (observations n p q).real {o | q-p ≤ cdfUpper n o.2 o.1}

theorem confidence_eq (n : ℕ) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    confidence n p q = 1-risk n p q := by
  classical
  let D : Set (Bool×ℕ) := {o | cdfUpper n o.2 o.1 < q-p}
  have hm : MeasurableSet D := D.to_countable.measurableSet
  have hrow (x : Bool) : binomial n q (Prod.mk x ⁻¹' D)=ENNReal.ofReal (row n p q x) := by
    rw [binomial_apply n hq]; unfold row bad
    congr 2
    apply Finset.filter_congr
    intro y hy
    change (cdfUpper n y x < q-p) ↔ (U n y x < q-p)
    rw [cdfUpper_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))]
  have hr (x : Bool) : 0 ≤ row n p q x := Finset.sum_nonneg fun y _ => w_nonneg n y hq
  letI := binomial_prob n hq
  letI := observations_prob n hp hq
  have he : {o : Bool×ℕ | q-p ≤ cdfUpper n o.2 o.1}=Dᶜ := by ext o; simp [D]
  rw [confidence,he,measureReal_compl hm,measureReal_univ_eq_one,measureReal_def,observations,
    Measure.prod_apply hm,bernoulli,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,lintegral_dirac,hrow,hrow]
  simp [smul_eq_mul,ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),ENNReal.toReal_mul,ENNReal.toReal_ofReal (hr _),
    ENNReal.toReal_ofReal hp.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),risk]

theorem probability_coverage {n : ℕ} (hn : 0<n) {p q : ℝ}
    (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) : 19/20 ≤ confidence n p q := by
  rw [confidence_eq n hp hq]; linarith [risk_le hn hp hq]

theorem probability_sharp {n : ℕ} (hn : 0<n) :
    sInf {c : ℝ | ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1, c=confidence n p q}=19/20 := by
  have e : {c : ℝ | ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1, c=confidence n p q}=coverages n := by
    ext c
    constructor <;> rintro ⟨p,hp,q,hq,he⟩ <;> refine ⟨p,hp,q,hq,?_⟩
    · simpa only [confidence_eq n hp hq] using he
    · rwa [confidence_eq n hp hq]
  rw [e]; exact sharp_infimum hn

theorem probability_edge (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    confidence n p 1 = if p<1/20 then 1-p else 1 := by
  rw [confidence_eq n hp ⟨zero_le_one,le_rfl⟩,risk_one n hp]
  split_ifs <;> ring

open scoped Topology in
theorem sharp_left_limit (n : ℕ) :
    Filter.Tendsto (fun p => confidence n p 1) (𝓝[<] (1/20:ℝ)) (𝓝 (19/20)) := by
  have he : ∀ᶠ (p:ℝ) in 𝓝[<] (1/20:ℝ), 1-p = confidence n p 1 := by
    have hp₀ : ∀ᶠ (p:ℝ) in 𝓝[<] (1/20:ℝ), 0<p :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [hp₀,self_mem_nhdsWithin] with p hp hlt
    change p < 1/20 at hlt
    rw [probability_edge n ⟨hp.le,by linarith⟩,if_pos hlt]
  have hlim : Filter.Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1/20:ℝ)) (𝓝 (1-1/20:ℝ)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show (1:ℝ)-1/20=19/20 by norm_num] at hlim
  exact hlim.congr' he

end Audit872
end


/- The following namespace reproduces the definitions from the registered source. -/
open scoped BigOperators
namespace OpenMath872
noncomputable section

def w (n j : ℕ) (t : ℝ) : ℝ :=
  (n.choose j : ℝ) * t ^ j * (1-t) ^ (n-j)
def F (n y : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (y+1), w n j t
def S (n y : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 1 else if 1 ≤ t then 0 else F n y t
def H (n y : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then (y+1 : ℝ)/(n+1 : ℝ)-t else if 1 ≤ t then 0 else
    (∑ j ∈ Finset.range (y+1), F (n+1) j t)/(n+1 : ℝ)
def U (n y : ℕ) (x : Bool) : ℝ :=
  sInf {t : ℝ | (if x then H n y t - H n y (t+1) else S n y t) ≤ 1/20}
def Coverage95 : Prop := ∀ (n : ℕ) (p q : ℝ), 0 < n →
  p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
    (∑ y ∈ Finset.range (n+1), w n y q *
      ((if U n y false < q-p then 1-p else 0) +
       (if U n y true < q-p then p else 0))) ≤ 1/20

end
end OpenMath872

namespace OpenMath872
noncomputable section
theorem formula_agrees {n y : ℕ} (hy : y ≤ n) (x : Bool) : U n y x = Audit872.U n y x := by
  cases x with
  | false => rfl
  | true =>
    unfold U Audit872.U Audit872.quant
    congr 1
    ext t
    change (Audit872.H n y t - Audit872.H n y (t+1) ≤ 1/20) ↔ Audit872.T n y t ≤ 1/20
    rw [Audit872.uniform_tail_formula hy]

def failure (n : ℕ) (p q : ℝ) :=
  ∑ y ∈ Finset.range (n+1), w n y q *
    ((if U n y false < q-p then 1-p else 0) + (if U n y true < q-p then p else 0))

theorem failure_eq (n : ℕ) (p q : ℝ) : failure n p q = Audit872.risk n p q := by
  rw [Audit872.risk_sum]; unfold failure
  apply Finset.sum_congr rfl
  intro y hy
  have hy' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  rw [formula_agrees hy' false,formula_agrees hy' true]
  rfl

theorem registered_coverage : Coverage95 := by
  intro n p q hn hp hq
  change failure n p q ≤ 1/20
  rw [failure_eq]; exact Audit872.risk_le hn hp hq

theorem boundary_failure (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    failure n p 1 = if p<1/20 then p else 0 := by
  rw [failure_eq]; exact Audit872.risk_one n hp

theorem registered_sharp {n : ℕ} (hn : 0<n) :
    sInf {c : ℝ | ∃ p ∈ Set.Icc (0:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1, c=1-failure n p q} = 19/20 := by
  simp only [failure_eq]
  exact Audit872.sharp_infimum hn

end
end OpenMath872

#print axioms Audit872.probability_coverage
#print axioms Audit872.probability_sharp
#print axioms Audit872.sharp_left_limit
#print axioms Audit872.cdfUpper_eq
#print axioms Audit872.mode_tail
#print axioms OpenMath872.registered_coverage
#print axioms OpenMath872.registered_sharp
#print axioms OpenMath872.boundary_failure
#print axioms Audit872.beta_minus_uniform
#print axioms Audit872.atom_minus_uniform
