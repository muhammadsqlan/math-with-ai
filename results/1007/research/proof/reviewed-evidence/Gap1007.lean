import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-!
# The forced leave of a six-mark difference packing

The registered target is `Gap1007.SixMarkGap1007`. The stronger theorem is
`Gap1007.sixMarkStrong`. The estimates hold at every positive integer scope.
This file targets Lean and mathlib v4.19.0.
-/
open scoped BigOperators
open Finset Real
namespace Gap1007

noncomputable section
def w (y : ℝ) (j : ℕ) : ℝ := cos (2 * (j:ℝ) * y)

lemma sineSmall {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t/2 ≤ sin t ∧ sin t ≤ t := by
  have h := Real.sin_bound (x := t) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  have h43 : t^4 ≤ t^3 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h31 : t^3 ≤ t := by simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ 3 by decide)
  constructor <;> nlinarith [abs_le.mp h, (abs_le.mp h).1, (abs_le.mp h).2, pow_nonneg h0 3]

lemma sinAbsLe {t : ℝ} (ht : 0 ≤ t) : |sin t| ≤ t := by
  rcases le_total t 1 with h | h
  · have h' := sineSmall ht h
    rw [abs_of_nonneg (by linarith [h'.1] : 0 ≤ sin t)]
    exact h'.2
  · exact (abs_sin_le_one _).trans h

lemma defectMono : Monotone (fun t : ℝ => t - sin t) := by
  intro a b h
  have hs := sinAbsLe (show 0 ≤ (b-a)/2 by linarith)
  have hc := abs_cos_le_one ((b+a)/2)
  have hh := mul_le_mul hs hc (abs_nonneg _) (by linarith : 0 ≤ (b-a)/2)
  have he := le_abs_self (sin ((b-a)/2) * cos ((b+a)/2))
  rw [abs_mul] at he
  dsimp
  linarith [sin_sub_sin b a]

lemma stepSum (v y : ℝ) :
    sin ((2*v+1)*y) - sin ((2*v-1)*y) = 2*sin y*cos (2*v*y) := by
  rw [sin_sub_sin]
  congr 2 <;> congr 1 <;> ring

lemma blockSum (k n : ℕ) (y : ℝ) :
    2*sin y*(∑ j ∈ Ico k (k+n), w y j) =
      sin ((2*((k:ℝ)+n)-1)*y) - sin ((2*(k:ℝ)-1)*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+n.succ = (k+n)+1 by omega, sum_Ico_succ_top (by omega), mul_add, ih]
    simp only [w, Nat.cast_add, Nat.cast_succ]
    have hs := stepSum ((k:ℝ)+n) y
    rw [show 2*((k:ℝ)+((n:ℝ)+1))-1 = 2*((k:ℝ)+n)+1 by ring]
    linarith

lemma blockLower (k n : ℕ) (y : ℝ) (hn : 0 ≤ sin (n*y)) :
    -(2*sin (n*y)) ≤ 2*sin y*(∑ j ∈ Ico k (k+n), w y j) := by
  rw [blockSum, sin_sub_sin]
  rw [show ((2*((k:ℝ)+n)-1)*y - (2*(k:ℝ)-1)*y)/2 = n*y by ring]
  have h := Real.neg_one_le_cos (((2*((k:ℝ)+n)-1)*y + (2*(k:ℝ)-1)*y)/2)
  nlinarith [mul_le_mul_of_nonneg_left h hn]

lemma dirichlet (U : ℕ) (y : ℝ) :
    2*sin y*(∑ j ∈ Ico 1 (1+U), w y j) = sin ((2*(U:ℝ)+1)*y) - sin y := by
  rw [blockSum]
  norm_num
  congr 2
  ring

lemma sumExchange {A B : Finset ℕ} {f : ℕ → ℝ} {v : ℝ} (hc : A.card = B.card)
    (ha : ∀ j ∈ A, f j ≤ v) (hb : ∀ j ∈ B, j ∉ A → v ≤ f j) :
    ∑ j ∈ A, f j ≤ ∑ j ∈ B, f j := by
  have h1 : ∑ j ∈ A \ B, f j ≤ ∑ _j ∈ A \ B, v :=
    sum_le_sum (fun j hj => ha j (mem_sdiff.mp hj).1)
  have h2 : ∑ _j ∈ B \ A, v ≤ ∑ j ∈ B \ A, f j :=
    sum_le_sum (fun j hj => hb j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
  simp only [sum_const, card_sdiff_comm hc] at h1
  simp only [sum_const] at h2
  have h3 := sum_inter_add_sum_diff A B f
  have h4 := sum_inter_add_sum_diff B A f
  rw [inter_comm B A] at h4
  linarith

/-- Compare the leave to the grid block in the centered interval of angular width
`2 * L.card * y`. This block can extend beyond the allowed marks. Its entries
are all at most the cutoff cosine and every other allowed entry is at least it. -/
lemma leaveLower (L : Finset ℕ) (y : ℝ) (hy : 0 < y)
    (hm : (L.card:ℝ)*y ≤ π) (hu : ∀ j ∈ L, 2*(j:ℝ)*y ≤ 2*π) :
    -(2*sin (L.card*y)) ≤ 2*sin y*(∑ j ∈ L, w y j) := by
  by_cases he : L = ∅
  · simp [he]
  have hpos : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hmy : 0 ≤ (L.card:ℝ)*y := by positivity
  have hymax : y ≤ π := by
    have : (1:ℝ) ≤ L.card := by exact_mod_cast hpos
    nlinarith [mul_nonneg (sub_nonneg.mpr this) hy.le]
  let t := (π - (L.card:ℝ)*y)/(2*y)
  let k := ⌈t⌉₊
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hk0 : π - (L.card:ℝ)*y ≤ 2*(k:ℝ)*y := by
    have hk := (div_le_iff₀ (by positivity : 0 < 2*y)).mp (Nat.le_ceil t)
    linarith
  have hk1 : 2*(k:ℝ)*y < π - (L.card:ℝ)*y + 2*y := by
    have hk : (k:ℝ) - 1 < (π - (L.card:ℝ)*y)/(2*y) := by linarith [Nat.ceil_lt_add_one ht]
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*y)).mp hk
    linarith
  have hcos (j : ℕ) : w y j = -cos |2*(j:ℝ)*y-π| := by
    simp [w, Real.cos_abs, Real.cos_sub_pi]
  let A := Ico k (k+L.card)
  have hcard : A.card = L.card := by simp [A]
  have hinside (j : ℕ) (hj : j ∈ A) : w y j ≤ -cos (L.card*y) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    have hl' : (k:ℝ) ≤ j := by exact_mod_cast hl
    have hr' : (j:ℝ)+1 ≤ (k:ℝ)+L.card := by exact_mod_cast hr
    rw [hcos]
    apply neg_le_neg
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hm
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hl') hy.le,
      mul_nonneg (sub_nonneg.mpr hr') hy.le]
  have houtside (j : ℕ) (hj : j ∈ L) (hja : j ∉ A) : -cos (L.card*y) ≤ w y j := by
    rw [hcos]
    apply neg_le_neg
    apply cos_le_cos_of_nonneg_of_le_pi hmy
    · exact abs_le.mpr ⟨by nlinarith [show 0 ≤ (j:ℝ)*y by positivity], by linarith [hu j hj]⟩
    · by_cases h : j < k
      · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
        have := neg_le_abs (2*(j:ℝ)*y-π)
        nlinarith [mul_nonneg (sub_nonneg.mpr h') hy.le]
      · have hg : k+L.card ≤ j := by
          by_contra! hh
          exact hja (mem_Ico.mpr ⟨le_of_not_gt h, hh⟩)
        have h' : (k:ℝ)+L.card ≤ j := by exact_mod_cast hg
        have := le_abs_self (2*(j:ℝ)*y-π)
        nlinarith [mul_nonneg (sub_nonneg.mpr h') hy.le]
  have hsum := sumExchange hcard hinside houtside
  apply (blockLower k L.card y (sin_nonneg_of_nonneg_of_le_pi hmy hm)).trans
  exact mul_le_mul_of_nonneg_left hsum (by have := sin_nonneg_of_nonneg_of_le_pi hy.le hymax; linarith)

abbrev Pair6 := {q : Fin 6 × Fin 6 // q.1 < q.2}

lemma rowPositive (t : Fin 6 → ℝ) :
    0 ≤ 6 + 2*∑ q : Pair6, cos (t q.val.2 - t q.val.1) := by
  let f := fun q : Fin 6 × Fin 6 => cos (t q.2 - t q.1)
  let g := fun q : Fin 6 × Fin 6 => if q.1 < q.2 then f q else 0
  have hu : (∑ q, g q) = ∑ q : Pair6, f q.val := by
    simp only [g, ← sum_filter]
    apply sum_subtype
    simp
  have hpoint (q : Fin 6 × Fin 6) :
      f q = (if q.1=q.2 then 1 else 0) + g q + g q.swap := by
    rcases q with ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [g,f,h,ne_of_lt h,not_lt.mpr h.le]
    · subst j; simp [g,f]
    · simp [g,f,h,ne_of_gt h,not_lt.mpr h.le, ← cos_neg (t i - t j)]
  have hdiag : (∑ q : Fin 6 × Fin 6, (if q.1=q.2 then (1:ℝ) else 0)) = 6 := by
    rw [Fintype.sum_prod_type]; simp
  have he : (∑ q, f q) = 6 + 2*∑ q : Pair6, f q.val := by
    calc
      _ = ∑ q : Fin 6 × Fin 6, ((if q.1=q.2 then (1:ℝ) else 0) + g q + g q.swap) :=
        sum_congr rfl (fun q _ => hpoint q)
      _ = _ := by
        simp only [sum_add_distrib, hdiag]
        have hswap : (∑ q : Fin 6 × Fin 6, g q.swap) = ∑ q, g q :=
          (Equiv.prodComm (Fin 6) (Fin 6)).sum_comp g
        rw [hswap, hu]
        ring
  change 0 ≤ 6 + 2*∑ q : Pair6, f q.val
  rw [← he]
  have hs : (∑ q, f q) = (∑ j, cos (t j))^2 + (∑ j, sin (t j))^2 := by
    rw [Fintype.sum_prod_type]
    simp only [f, cos_sub, sq, sum_mul, mul_sum, sum_add_distrib]
  rw [hs]
  positivity

def gap {b : ℕ} (a : Fin b → Fin 6 → ℕ) (q : Fin b × Pair6) := a q.1 q.2.val.2 - a q.1 q.2.val.1

lemma packing (U b : ℕ) (a : Fin b → Fin 6 → ℕ)
    (ha : ∀ i, StrictMono (a i)) (hU : ∀ i j, a i j ≤ U) (hin : Function.Injective (gap a))
    (y : ℝ) : ∃ L : Finset ℕ, L ⊆ Ico 1 (1+U) ∧ L.card + 15*b = U ∧
      0 ≤ 6*(b:ℝ) + 2*((∑ j ∈ Ico 1 (1+U), w y j) - ∑ j ∈ L, w y j) := by
  let D := univ.image (gap a)
  let S := Ico 1 (1+U)
  have hs : D ⊆ S := by
    intro j hj
    obtain ⟨⟨i,q⟩,_,rfl⟩ := mem_image.mp hj
    have h := ha i q.property
    have h' := hU i q.val.2
    simp only [S, mem_Ico, gap]
    omega
  have hd : D.card = 15*b := by
    have hp : Fintype.card Pair6 = 15 := by decide
    simp [D, card_image_of_injective _ hin, hp, Nat.mul_comm]
  have hc := card_sdiff_add_card_eq_card hs
  have hsum := sum_sdiff (f:=w y) hs
  have htot (i : Fin b) : 0 ≤ 6 + 2*∑ q : Pair6, w y (gap a (i,q)) := by
    convert rowPositive (fun j => 2*(a i j:ℝ)*y) using 2
    congr 1
    apply sum_congr rfl
    intro q _
    dsimp [w,gap]
    rw [Nat.cast_sub (ha i q.property).le]
    congr 1
    ring
  have hf := sum_nonneg (s:=univ) (fun i _ => htot i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum] at hf
  have hD : (∑ j ∈ D, w y j) = ∑ i, ∑ q : Pair6, w y (gap a (i,q)) := by
    dsimp only [D]
    rw [sum_image (fun _ _ _ _ h => hin h), Fintype.sum_prod_type]
  refine ⟨S \ D, sdiff_subset, ?_, ?_⟩
  · simpa [S,hd] using hc
  · change 0 ≤ 6*(b:ℝ) + 2*((∑ j ∈ S, w y j) - ∑ j ∈ S \ D, w y j)
    linarith

/-! Fixed-point interval certificates for two real trigonometric signs.
The base estimate comes from `Real.sin_bound` and `Real.cos_bound`.
Ten doublings propagate rational error bounds. -/
lemma prodApprox {u v a b e : ℝ} (hu : |u-a| ≤ e) (hv : |v-b| ≤ e)
    (hV : |v| ≤ 1) (hA : |a| ≤ 1) :
    |u*v-a*b| ≤ 2*e := by
  rw [show u*v-a*b = (u-a)*v + a*(v-b) by ring]
  have h1 := mul_le_mul hu hV (abs_nonneg _) (le_trans (abs_nonneg _) hu)
  have h2 := mul_le_mul hA hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have h := abs_add_le ((u-a)*v) (a*(v-b))
  simp only [abs_mul] at h
  linarith

def Near (t s c e : ℝ) := |sin t-s| ≤ e ∧ |cos t-c| ≤ e

lemma startApprox {t s c e : ℝ} (ht : |t| ≤ 1)
    (hs : |t^4| *(5/96)+ |t-t^3/6-s| ≤ e)
    (hc : |t^4| *(5/96)+ |1-t^2/2-c| ≤ e) : Near t s c e := by
  have ha := Real.sin_bound ht
  have hb := Real.cos_bound ht
  rw [abs_pow] at hs hc
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add_right ha _).trans hs),
    (abs_sub_le _ _ _).trans ((add_le_add_right hb _).trans hc)⟩

lemma twiceApprox {t s c e u v f : ℝ} (h : Near t s c e) (hs : |s| ≤ 1) (hc : |c| ≤ 1)
    (hu : 4*e + |2*s*c-u| ≤ f) (hv : 4*e + |2*c^2-1-v| ≤ f) : Near (2*t) u v f := by
  have hp := prodApprox h.1 h.2 (abs_cos_le_one _) hs
  have hq := prodApprox h.2 h.2 (abs_cos_le_one _) hc
  constructor
  · rw [sin_two_mul]
    have hd : 2*sin t*cos t - 2*s*c = 2*(sin t*cos t-s*c) := by ring
    have ha := abs_sub_le (2*sin t*cos t) (2*s*c) u
    rw [hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    linarith
  · rw [cos_two_mul]
    have hd : 2*cos t^2-1-(2*c^2-1) = 2*(cos t*cos t-c*c) := by ring
    have ha := abs_sub_le (2*cos t^2-1) (2*c^2-1) v
    rw [hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    linarith

noncomputable def g (x : ℝ) := sin x-x*cos x

lemma signr : 0 < g (449/100) := by
  have h0 : Near (4490 / 1024000) (4384751575 / 1000000000000) (999990386931 / 1000000000000) (50 / 1000000000000) := by
    apply startApprox <;> norm_num [abs_eq_max_neg, max_def]
  have h1 : Near (4490 / 512000) (8769418847 / 1000000000000) (999961547907 / 1000000000000) (210 / 1000000000000) := by
    rw [show ((4490:ℝ) / 512000) = 2*(4490 / 1024000) by norm_num]
    apply twiceApprox h0 <;> norm_num [abs_eq_max_neg, max_def]
  have h2 : Near (4490 / 256000) (17538163290 / 1000000000000) (999846194586 / 1000000000000) (850 / 1000000000000) := by
    rw [show ((4490:ℝ) / 256000) = 2*(4490 / 512000) by norm_num]
    apply twiceApprox h1 <;> norm_num [abs_eq_max_neg, max_def]
  have h3 : Near (4490 / 128000) (35070931651 / 1000000000000) (999384825657 / 1000000000000) (3410 / 1000000000000) := by
    rw [show ((4490:ℝ) / 128000) = 2*(4490 / 256000) by norm_num]
    apply twiceApprox h2 <;> norm_num [abs_eq_max_neg, max_def]
  have h4 : Near (4490 / 64000) (70098713827 / 1000000000000) (997540059506 / 1000000000000) (13650 / 1000000000000) := by
    rw [show ((4490:ℝ) / 64000) = 2*(4490 / 128000) by norm_num]
    apply twiceApprox h3 <;> norm_num [abs_eq_max_neg, max_def]
  have h5 : Near (4490 / 32000) (139852550324 / 1000000000000) (990172340640 / 1000000000000) (54610 / 1000000000000) := by
    rw [show ((4490:ℝ) / 32000) = 2*(4490 / 64000) by norm_num]
    apply twiceApprox h4 <;> norm_num [abs_eq_max_neg, max_def]
  have h6 : Near (4490 / 16000) (276956254198 / 1000000000000) (960882528336 / 1000000000000) (218450 / 1000000000000) := by
    rw [show ((4490:ℝ) / 16000) = 2*(4490 / 32000) by norm_num]
    apply twiceApprox h5 <;> norm_num [abs_eq_max_neg, max_def]
  have h7 : Near (4490 / 8000) (532244851545 / 1000000000000) (846590466521 / 1000000000000) (873810 / 1000000000000) := by
    rw [show ((4490:ℝ) / 8000) = 2*(4490 / 16000) by norm_num]
    apply twiceApprox h6 <;> norm_num [abs_eq_max_neg, max_def]
  have h8 : Near (4490 / 4000) (901186834345 / 1000000000000) (433430836008 / 1000000000000) (3495250 / 1000000000000) := by
    rw [show ((4490:ℝ) / 4000) = 2*(4490 / 8000) by norm_num]
    apply twiceApprox h7 <;> norm_num [abs_eq_max_neg, max_def]
  have h9 : Near (4490 / 2000) (781204326020 / 1000000000000) (-624275420794 / 1000000000000) (13981010 / 1000000000000) := by
    rw [show ((4490:ℝ) / 2000) = 2*(4490 / 4000) by norm_num]
    apply twiceApprox h8 <;> norm_num [abs_eq_max_neg, max_def]
  have h10 : Near (4490 / 1000) (-975373318705 / 1000000000000) (-220560397984 / 1000000000000) (55924050 / 1000000000000) := by
    rw [show ((4490:ℝ) / 1000) = 2*(4490 / 2000) by norm_num]
    apply twiceApprox h9 <;> norm_num [abs_eq_max_neg, max_def]
  obtain ⟨hs,hc⟩ := h10
  norm_num at hs hc
  norm_num [g]
  linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hc).1,(abs_le.mp hc).2]
lemma signs : g (2247/500) < 0 := by
  have h0 : Near (4494 / 1024000) (4388657787 / 1000000000000) (999990369795 / 1000000000000) (50 / 1000000000000) := by
    apply startApprox <;> norm_num [abs_eq_max_neg, max_def]
  have h1 : Near (4494 / 512000) (8777231047 / 1000000000000) (999961479366 / 1000000000000) (210 / 1000000000000) := by
    rw [show ((4494:ℝ) / 512000) = 2*(4494 / 1024000) by norm_num]
    apply twiceApprox h0 <;> norm_num [abs_eq_max_neg, max_def]
  have h2 : Near (4494 / 256000) (17553785885 / 1000000000000) (999845920430 / 1000000000000) (850 / 1000000000000) := by
    rw [show ((4494:ℝ) / 256000) = 2*(4494 / 512000) by norm_num]
    apply twiceApprox h1 <;> norm_num [abs_eq_max_neg, max_def]
  have h3 : Near (4494 / 128000) (35102162409 / 1000000000000) (999383729202 / 1000000000000) (3410 / 1000000000000) := by
    rw [show ((4494:ℝ) / 128000) = 2*(4494 / 256000) by norm_num]
    apply twiceApprox h2 <;> norm_num [abs_eq_max_neg, max_def]
  have h4 : Near (4494 / 64000) (70161059944 / 1000000000000) (997535676388 / 1000000000000) (13650 / 1000000000000) := by
    rw [show ((4494:ℝ) / 64000) = 2*(4494 / 128000) by norm_num]
    apply twiceApprox h3 <;> norm_num [abs_eq_max_neg, max_def]
  have h5 : Near (4494 / 32000) (139976320774 / 1000000000000) (990154851335 / 1000000000000) (54610 / 1000000000000) := by
    rw [show ((4494:ℝ) / 32000) = 2*(4494 / 64000) by norm_num]
    apply twiceApprox h4 <;> norm_num [abs_eq_max_neg, max_def]
  have h6 : Near (4494 / 16000) (277196466173 / 1000000000000) (960813259245 / 1000000000000) (218450 / 1000000000000) := by
    rw [show ((4494:ℝ) / 16000) = 2*(4494 / 32000) by norm_num]
    apply twiceApprox h5 <;> norm_num [abs_eq_max_neg, max_def]
  have h7 : Near (4494 / 8000) (532668080230 / 1000000000000) (846324238282 / 1000000000000) (873810 / 1000000000000) := by
    rw [show ((4494:ℝ) / 8000) = 2*(4494 / 16000) by norm_num]
    apply twiceApprox h6 <;> norm_num [abs_eq_max_neg, max_def]
  have h8 : Near (4494 / 4000) (901619814516 / 1000000000000) (432529432609 / 1000000000000) (3495250 / 1000000000000) := by
    rw [show ((4494:ℝ) / 4000) = 2*(4494 / 8000) by norm_num]
    apply twiceApprox h7 <;> norm_num [abs_eq_max_neg, max_def]
  have h9 : Near (4494 / 2000) (779954213603 / 1000000000000) (-625836579854 / 1000000000000) (13981010 / 1000000000000) := by
    rw [show ((4494:ℝ) / 2000) = 2*(4494 / 4000) by norm_num]
    apply twiceApprox h8 <;> norm_num [abs_eq_max_neg, max_def]
  have h10 : Near (4494 / 1000) (-976247754968 / 1000000000000) (-216657150633 / 1000000000000) (55924050 / 1000000000000) := by
    rw [show ((4494:ℝ) / 1000) = 2*(4494 / 2000) by norm_num]
    apply twiceApprox h9 <;> norm_num [abs_eq_max_neg, max_def]
  obtain ⟨hs,hc⟩ := h10
  norm_num at hs hc
  norm_num [g]
  linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

def base (x : ℝ) := (5 * (-2 * sin x / x) - 2)/8
def h (x t : ℝ) := t - (2/x)*sin (x*t/2)
def gain (x : ℝ) := (5/4)*h x (base x)

lemma piLower : (3:ℝ) ≤ π := by
  have h0 := sinAbsLe (show 0 ≤ π/6 by positivity)
  rw [sin_pi_div_six] at h0
  norm_num [abs_div] at h0
  linarith

lemma quarterSine {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ π/2) : u/4 ≤ sin u := by
  rcases le_total u 1 with h1|h1
  · linarith [(sineSmall hu h1).1]
  · have hh : sin 1 ≤ sin u := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hU h1
    linarith [(sineSmall (t:=1) (by norm_num) (by norm_num)).1, pi_le_four]

lemma signFactor {u v : ℝ} (hu : 0 ≤ u) (hU : u ≤ π/2) (hv : 4 ≤ v) :
    0 ≤ v*sin u-u*cos u := by
  have hs := quarterSine hu hU
  have hpos : 0 ≤ sin u := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) hpos, mul_le_mul_of_nonneg_left (cos_le_one u) hu]

/-- Centering both addition formulas at a root of the tangent equation gives
an elementary sign test on either side of it. -/
lemma rootExpand {x : ℝ} (hs : sin x = x*cos x) (t : ℝ) : g t = cos x*((1+t*x)*sin (t-x)-(t-x)*cos (t-x)) := by
  have a := sin_add x (t-x)
  have b := cos_add x (t-x)
  rw [show x+(t-x)=t by ring, hs] at a b
  unfold g
  rw [a,b]
  ring

lemma rootData {x : ℝ} (hx0 : π < x) (hx1 : x < 3*π/2) (ht : tan x = x) :
    449/100 < x ∧ x < 2247/500 ∧ sin x = x*cos x ∧ cos x < 0 := by
  have hx : 0 < x := pi_pos.trans hx0
  have hc : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hs : sin x = x*cos x := (div_eq_iff hc.ne).mp ((tan_eq_sin_div_cos x).symm.trans ht)
  have key := rootExpand hs
  refine ⟨?_, ?_, hs, hc⟩
  · by_contra! he
    have h0 : 0 ≤ 449/100-x := by linarith
    have h1 : 449/100-x ≤ π/2 := by linarith [piLower]
    have hp := signFactor h0 h1 (show 4 ≤ 1+449/100*x by linarith [piLower])
    linarith [key (449/100), mul_nonpos_of_nonpos_of_nonneg hc.le hp, signr]
  · by_contra! he
    have h0 : 0 ≤ x-2247/500 := by linarith
    have h1 : x-2247/500 ≤ π/2 := by linarith [pi_le_four]
    have hp := signFactor h0 h1 (show 4 ≤ 1+2247/500*x by linarith [piLower])
    have hk := key (2247/500)
    rw [show 2247/500-x = -(x-2247/500) by ring, sin_neg, cos_neg] at hk
    nlinarith only [hk, mul_nonpos_of_nonpos_of_nonneg hc.le hp, signs]

lemma baseBounds {x : ℝ} (hx0 : π < x) (hx1 : x < 3*π/2) (ht : tan x = x) :
    43/2000 < base x ∧ base x < 1/4 := by
  obtain ⟨h1,h2,hs,hc⟩ := rootData hx0 hx1 ht
  have hx : 0 < x := by linarith
  let u := -cos x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have he : (1+x*x)*(u*u) = 1 := by
    dsimp [u]
    nlinarith only [hs ▸ sin_sq_add_cos_sq x]
  have hf : base x = (10*u-2)/8 := by
    unfold base u
    rw [hs]
    field_simp
    ring
  rw [hf]
  constructor
  · by_contra! hh
    have h3 : u ≤ (8*(43/2000)+2)/10 := by linarith
    have h4 := mul_self_le_mul_self hu h3
    have h5 := mul_self_le_mul_self hx.le h2.le
    have h6 := mul_le_mul (add_le_add_left h5 1) h4 (mul_nonneg hu hu) (by norm_num)
    rw [he] at h6
    norm_num at h6
  · by_contra! hh
    have h3 : (2:ℝ)/5 ≤ u := by linarith
    have h4 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2/5) h3
    have h5 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 449/100) h1.le
    have h6 := mul_le_mul (add_le_add_left h5 1) h4 (by norm_num) (by positivity)
    rw [he] at h6
    norm_num at h6

theorem rootUnique : ∃! x : ℝ, π < x ∧ x < 3*π/2 ∧ tan x=x := by
  have hcont : Continuous g := continuous_sin.sub (continuous_id.mul continuous_cos)
  obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc' (by norm_num : (449/100 : ℝ) ≤ 2247/500)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (g (2247/500)) (g (449/100)) from ⟨signs.le,signr.le⟩)
  obtain ⟨hl,hr⟩ := hx
  have hp : π < x := by linarith [pi_le_four]
  have hq : x < 3*π/2 := by linarith [piLower]
  have hcos : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith)
  have htan : tan x = x := by
    rw [tan_eq_sin_div_cos, div_eq_iff hcos.ne]; exact sub_eq_zero.mp hgx
  refine ⟨x,⟨hp,hq,htan⟩,?_⟩
  have separate {v w : ℝ} (hv : π < v ∧ v < 3*π/2 ∧ tan v=v)
      (hw : π < w ∧ w < 3*π/2 ∧ tan w=w) (hlt : v < w) : False := by
    obtain ⟨rv,sv,hsv,hcv⟩ := rootData hv.1 hv.2.1 hv.2.2
    obtain ⟨rw',sw,hsw,_⟩ := rootData hw.1 hw.2.1 hw.2.2
    have hd : 0 < w-v := sub_pos.mpr hlt
    have hdu : w-v ≤ π/2 := by linarith [piLower]
    have hspos := sin_pos_of_pos_of_lt_pi hd (by linarith [pi_pos])
    have hprod : (4:ℝ) < 1 + w*v := by nlinarith [mul_lt_mul_of_pos_right rw' (by linarith : 0<v)]
    have hfac : 0 < (1+w*v)*sin (w-v)-(w-v)*cos (w-v) := by
      nlinarith only [quarterSine hd.le hdu, mul_lt_mul_of_pos_right hprod hspos,
        mul_le_mul_of_nonneg_left (cos_le_one (w-v)) hd.le]
    have hbad := mul_neg_of_neg_of_pos hcv hfac
    have he := rootExpand hsv w
    unfold g at he
    linarith
  intro w hw
  rcases lt_trichotomy w x with hh|hh|hh
  · exact (separate hw ⟨hp,hq,htan⟩ hh).elim
  · exact hh
  · exact (separate ⟨hp,hq,htan⟩ hw hh).elim

lemma hMono {x : ℝ} (hx : 0 < x) : Monotone (h x) := by
  intro a b hab
  have he (t : ℝ) : h x t = (2/x)*(x*t/2 - sin (x*t/2)) := by
    unfold h
    field_simp
    ring
  rw [he,he]
  exact mul_le_mul_of_nonneg_left (defectMono (by linarith [mul_le_mul_of_nonneg_left hab hx.le]))
    (by positivity)

/-- The fourth-order sine estimate already supplies the requested rational gain. -/
lemma gainBounds {x : ℝ} (hx0 : π < x) (hx1 : x < 3*π/2) (ht : tan x = x) :
    1/100000 < gain x ∧ base x + gain x < 1 := by
  obtain ⟨hr,hs,_,_⟩ := rootData hx0 hx1 ht
  obtain ⟨hc, hc1⟩ := baseBounds hx0 hx1 ht
  have hx : 0 < x := by linarith
  let d : ℝ := 43/2000
  let z := x*d/2
  have hz : 0 ≤ z := by dsimp [z,d]; positivity
  have hz1 : z < 1/20 := by dsimp [z,d]; linarith
  have hb := Real.sin_bound (x:=z) (by rw [abs_of_nonneg hz]; linarith)
  rw [abs_of_nonneg hz] at hb
  have hh : 21/128*z^3 ≤ z - sin z := by
    have hh' := mul_nonneg (pow_nonneg hz 3) (sub_nonneg.mpr hz1.le)
    nlinarith only [hh', (abs_le.mp hb).2]
  have hgain : 105/2048*x^2*d^3 ≤ (5/4)*h x d := by
    have he : (5/4)*h x d = (5/(2*x))*(z-sin z) := by
      dsimp [h,z]
      field_simp
      ring
    rw [he]
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5/(2*x)))
    dsimp [z]
    field_simp [ne_of_gt hx]
    ring
  constructor
  · have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 449/100) hr.le
    have hcomp := hMono hx hc.le
    unfold gain
    dsimp [d] at hgain
    linarith
  · have hp : 0 ≤ sin (x*base x/2) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · have : 0 ≤ base x := by linarith
        positivity
      · have hh := mul_le_mul_of_nonneg_left hc1.le hx.le
        linarith [pi_pos]
    have hnn := mul_nonneg (by positivity : 0 ≤ 2/x) hp
    unfold gain h
    linarith

lemma finiteStep {b m V y x p : ℝ} (hx : 0 < x) (hV : 0 < V) (hb : 1 ≤ b)
    (hy : 0 ≤ y) (hcount : 15*b+m+1/2 = V)
    (hfreq : 2*V*y = x) (hprop : p*V = m)
    (hF : 0 ≤ (6*b-1)*sin y + sin x + 2*sin (m*y)) :
    base x + 5/4*h x p + 3/(4*V) ≤ p := by
  have hangle : x*p/2 = m*y := by rw [← hfreq, ← hprop]; ring
  have hsy : sin y ≤ y := (le_abs_self _).trans (sinAbsLe hy)
  have hh : 0 ≤ (6*b-1)*y + sin x + 2*sin (m*y) := by
    linarith [mul_le_mul_of_nonneg_left hsy (show 0 ≤ 6*b-1 by linarith)]
  have hydiv : y/x = 1/(2*V) := by
    apply (div_eq_div_iff hx.ne' (by positivity : (2:ℝ)*V ≠ 0)).mpr
    linarith
  have hmdiv : m/V = p := (div_eq_iff hV.ne').mpr hprop.symm
  have hnorm := congrArg (fun z : ℝ => z/V) hcount
  dsimp only at hnorm
  rw [add_div,add_div,div_self hV.ne',hmdiv] at hnorm
  have hcoeff : (6*b-1)*(1/(2*V)) = (1-p)/5 - 3/(5*V) := by
    simp only [div_eq_mul_inv, mul_inv_rev] at hnorm ⊢
    linarith only [hnorm]
  have hN := div_nonneg hh hx.le
  rw [add_div,add_div,mul_div_assoc,hydiv,hcoeff] at hN
  unfold base h
  rw [hangle]
  simp only [div_eq_mul_inv, mul_inv_rev] at hN ⊢
  linarith only [hN]

theorem sixMarkStrong (x : ℝ) (hx0 : π < x) (hx1 : x < 3*π/2) (ht : tan x=x)
    (U b : ℕ) (a : Fin b → Fin 6 → ℕ) (hU : 0 < U)
    (ha : ∀ i, a i 0 = 0 ∧ StrictMono (a i)) (hmax : ∀ i j, a i j ≤ U)
    (hin : Function.Injective (fun q : Fin b × Pair6 => a q.1 q.2.val.2 - a q.1 q.2.val.1)) :
    (base x + gain x)*(U:ℝ) ≤ (U:ℝ)-15*(b:ℝ) := by
  have hx : 0 < x := pi_pos.trans hx0
  have hUr : 0 < (U:ℝ) := by exact_mod_cast hU
  by_cases hb : b=0
  · subst b
    simpa using mul_le_mul_of_nonneg_right (gainBounds hx0 hx1 ht).2.le hUr.le
  let V : ℝ := U+1/2
  let y := x/(2*V)
  have hV : 0 < V := by dsimp [V]; positivity
  have hy : 0 < y := div_pos hx (by positivity)
  obtain ⟨L,hsub,hcount,hpack⟩ := packing U b a (fun i => (ha i).2) hmax hin y
  let p : ℝ := L.card/V
  have hprop : p*V = L.card := div_mul_cancel₀ _ hV.ne'
  have hfreq : 2*V*y = x := by dsimp [y]; field_simp
  have hUy : (U:ℝ)*y < x/2 := by
    have hh : (U:ℝ) < V := by dsimp [V]; linarith
    nlinarith [mul_lt_mul_of_pos_right hh hy]
  have hcountR : (L.card:ℝ) + 15*(b:ℝ) = (U:ℝ) := by exact_mod_cast hcount
  have hcU : (L.card:ℝ) ≤ U := by linarith [show 0 ≤ (b:ℝ) by positivity]
  have hmy : (L.card:ℝ)*y ≤ π := by
    linarith [mul_le_mul_of_nonneg_right hcU hy.le, pi_pos]
  have hL := leaveLower L y hy hmy (by
    intro j hj
    have hg := (mem_Ico.mp (hsub hj)).2
    have hjU : (j:ℝ) ≤ U := by exact_mod_cast (show j ≤ U by omega)
    nlinarith [mul_le_mul_of_nonneg_right hjU hy.le, pi_pos])
  have hsy : 0 ≤ sin y := by
    apply sin_nonneg_of_nonneg_of_le_pi hy.le
    have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hU
    nlinarith [mul_le_mul_of_nonneg_right hU1 hy.le, pi_pos]
  have hd := dirichlet U y
  rw [show (2*(U:ℝ)+1)*y=x by convert hfreq using 2; dsimp [V]; ring] at hd
  have hF : 0 ≤ (6*(b:ℝ)-1)*sin y + sin x + 2*sin ((L.card:ℝ)*y) := by
    nlinarith only [mul_nonneg hpack hsy,hd,hL]
  have hrec := finiteStep hx hV (by exact_mod_cast (show 1 ≤ b by omega)) hy.le
      (show 15*(b:ℝ)+(L.card:ℝ)+1/2=V by dsimp [V]; linarith) hfreq hprop hF
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have hh0 := hMono hx p0
  have hz : h x 0 = 0 := by simp [h]
  rw [hz] at hh0
  have hc : base x ≤ p := by linarith [show 0 ≤ 3/(4*V) by positivity]
  have hh := hMono hx hc
  have hh' : base x + gain x ≤ p := by unfold gain; linarith [show 0 ≤ 3/(4*V) by positivity]
  have hEnd : p*(U:ℝ) ≤ L.card := by
    rw [← hprop]
    exact mul_le_mul_of_nonneg_left (by dsimp [V]; linarith) p0
  linarith [mul_le_mul_of_nonneg_right hh' hUr.le]

theorem sixMarkRational (x : ℝ) (hx0 : π < x) (hx1 : x < 3*π/2) (ht : tan x=x)
    (U b : ℕ) (a : Fin b → Fin 6 → ℕ) (hU : 0 < U)
    (ha : ∀ i, a i 0 = 0 ∧ StrictMono (a i)) (hmax : ∀ i j, a i j ≤ U)
    (hin : Function.Injective (fun q : Fin b × Pair6 => a q.1 q.2.val.2 - a q.1 q.2.val.1)) :
    ((5*(-2*sin x/x)-2)/8 + 1/100000)*(U:ℝ) ≤ (U:ℝ)-15*(b:ℝ) := by
  apply le_trans _ (sixMarkStrong x hx0 hx1 ht U b a hU ha hmax hin)
  exact mul_le_mul_of_nonneg_right (add_le_add_left (gainBounds hx0 hx1 ht).1.le (base x)) (Nat.cast_nonneg _)

/-- The registration's literal proposition, with its hypotheses in the original order. -/
def SixMarkGap1007 : Prop :=
  ∀ (x : ℝ), Real.pi < x → x < 3 * Real.pi / 2 → Real.tan x = x →
    ∀ (U b : ℕ) (a : Fin b → Fin 6 → ℕ), 0 < U →
      (∀ i, a i 0 = 0 ∧ StrictMono (a i)) →
      (∀ i j, a i j ≤ U) →
      Function.Injective
        (fun q : Fin b × Pair6 => a q.1 q.2.val.2 - a q.1 q.2.val.1) →
      let c := (5 * (-2 * Real.sin x / x) - 2) / 8
      (c + 1 / 100000) * (U : ℝ) ≤ (U : ℝ) - 15 * (b : ℝ)

theorem verified : SixMarkGap1007 := sixMarkRational

#print axioms verified
#print axioms rootUnique
#print axioms sixMarkStrong
#print axioms sixMarkRational
end
end Gap1007
