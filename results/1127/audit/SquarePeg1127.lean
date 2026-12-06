import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped Topology Interval NNReal

namespace SquarePeg1127

/-!
# The sharp quantitative square peg bound for two Lipschitz graphs

`intervalProjection` uses functions on the closed interval. `euclideanSquare`
spells out all four vertices and the Euclidean side length. `optimal` rules
out each larger universal coefficient, quantifying over all orientations.
-/


private lemma affineIntegral (A B m n : ℝ) :
    (∫ x in m..n, A * x + B) = (n-m) * (A * (m+n)/2 + B) := by
  let P := fun x : ℝ => (A/2) * x^2 + B * x
  have hP (x : ℝ) : HasDerivAt P (A*x+B) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (A/2)).add
      ((hasDerivAt_id x).const_mul B) using 1
    simp [P]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun x _ => hP x)
    ((continuous_const.mul continuous_id).add continuous_const |>.intervalIntegrable m n)]
  dsimp [P]
  ring

private lemma upperEnvelope (w : ℝ → ℝ) (hw : LipschitzWith 1 w) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, w x) - (b-a)*(w a + w b)/2 ≤ ((b-a)^2 - (w a-w b)^2)/4 := by
  let m := (a+b+w b-w a)/2
  have lip (x y : ℝ) : |w x - w y| ≤ |x-y| := by simpa [Real.dist_eq] using hw.dist_le_mul x y
  have habs := abs_le.mp (lip b a)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at habs
  have ham : a ≤ m := by dsimp [m]; linarith [habs.1]
  have hmb : m ≤ b := by dsimp [m]; linarith [habs.2]
  have h₁ : (∫ x in a..m, w x) ≤ ∫ x in a..m, 1*x+(w a-a) := by
    apply intervalIntegral.integral_mono_on ham (hw.continuous.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).add continuous_const |>.intervalIntegrable _ _)
    intro x hx
    have hi := (abs_le.mp (lip x a)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
    dsimp only [id]
    linarith
  have h₂ : (∫ x in m..b, w x) ≤ ∫ x in m..b, (-1)*x+(w b+b) := by
    apply intervalIntegral.integral_mono_on hmb (hw.continuous.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).add continuous_const |>.intervalIntegrable _ _)
    intro x hx
    have hi := (abs_le.mp (lip x b)).2
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at hi
    dsimp only [id]
    linarith
  rw [affineIntegral] at h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.continuous.intervalIntegrable a m)
    (hw.continuous.intervalIntegrable m b)]
  dsimp [m] at h₁ h₂ ⊢
  nlinarith only [h₁, h₂]

/-- The exact trapezoidal-error bound for a 1-Lipschitz profile. -/
theorem envelope (w : ℝ → ℝ) (hw : LipschitzWith 1 w) {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, w x) - (b-a)*(w a+w b)/2| ≤ ((b-a)^2-(w a-w b)^2)/4 := by
  refine abs_le.mpr ⟨?_, upperEnvelope w hw hab⟩
  have hh : LipschitzWith 1 (fun x => - w x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hw.dist_le_mul x y
  have e := upperEnvelope (fun x => -w x) hh hab
  rw [intervalIntegral.integral_neg] at e
  dsimp at e
  nlinarith only [e]

/-- Split the profile at zero to control the variational potential by squares. -/
theorem potentialBounds (w : ℝ → ℝ) (hw : LipschitzWith 1 w) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : w (-u) = v) (hr : w v = u) :
    (w 0)^2 ≤ 2 * (∫ r in -u..v, w r) - 2*u*v ∧
    2 * (∫ r in -u..v, w r) - 2*u*v ≤ (u+v)^2 := by
  have A := abs_le.mp (envelope w hw (a := -u) (b := 0) (by linarith))
  have B := abs_le.mp (envelope w hw (a := 0) (b := v) hv)
  rw [hl] at A
  rw [hr] at B
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.continuous.intervalIntegrable (-u) 0)
    (hw.continuous.intervalIntegrable 0 v)]
  constructor
  · nlinarith only [A.1,B.1]
  · nlinarith only [A.2,B.2,sq_nonneg (u+v-w 0)]


abbrev Corners (a b : ℝ) := Fin 4 → Icc a b

def X {a b : ℝ} (z : Corners a b) (i : Fin 4) : ℝ := z i
def P {a b : ℝ} (z : Corners a b) := X z 1 - X z 0
def Q {a b : ℝ} (z : Corners a b) := X z 0 - X z 2

/-- Ordered corners are lower left, lower right, upper left, upper right.
The scale k multiplies all vertical ordinates. -/
def Fits {a b : ℝ} (f g : ℝ → ℝ) (k : ℝ) (z : Corners a b) : Prop :=
  X z 3 = X z 1-Q z ∧ |Q z| ≤ P z ∧
  k*(f (X z 1)-f (X z 0)) = Q z ∧
  k*(g (X z 2)-f (X z 0)) = P z ∧
  k*(g (X z 3)-f (X z 0)) = P z + Q z ∧
  ∀ t ∈ Icc a b, k*(g t-f t) ≤ 2*P z

/-- Exact universal quantitative statement, using all gap values in place of max. -/
def SharpProjection : Prop :=
  ∀ (a b : ℝ) (f g : ℝ → ℝ), a < b →
  LipschitzOnWith 1 f (Icc a b) → LipschitzOnWith 1 g (Icc a b) →
  f a = g a → f b = g b → (∀ t ∈ Ioo a b, f t < g t) →
  ∃ z : Corners a b, 0 < P z ∧ Fits f g 1 z

/-- Pass scaled graph identities and the uniform gap bound through a compact subsequence. -/
theorem compactLimit {a b : ℝ} (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 1))
    (h : ∀ n, ∃ z : Corners a b, Fits f g (k n) z) :
    ∃ z : Corners a b, Fits f g 1 z := by
  choose z hz using h
  obtain ⟨v, _, σ, hσ, hv⟩ := isCompact_univ.tendsto_subseq
    (s := (Set.univ : Set (Corners a b))) (x := z) (fun _ => Set.mem_univ _)
  have K := hk.comp hσ.tendsto_atTop
  have V (i : Fin 4) : Tendsto (fun n => z (σ n) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hv
  have C (i : Fin 4) : Tendsto (fun n => X (z (σ n)) i) atTop (𝓝 (X v i)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (V i)
  have F (i : Fin 4) : Tendsto (fun n => f (X (z (σ n)) i)) atTop (𝓝 (f (X v i))) :=
    hf.restrict.continuousAt.tendsto.comp (V i)
  have G (i : Fin 4) : Tendsto (fun n => g (X (z (σ n)) i)) atTop (𝓝 (g (X v i))) :=
    hg.restrict.continuousAt.tendsto.comp (V i)
  have pp := (C 1).sub (C 0)
  have qq := (C 0).sub (C 2)
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (C 3) ((C 1).sub qq)
      (.of_forall (fun n => (hz (σ n)).1))
  · exact le_of_tendsto_of_tendsto qq.abs pp (.of_forall (fun n => (hz (σ n)).2.1))
  · exact tendsto_nhds_unique_of_eventuallyEq (K.mul ((F 1).sub (F 0))) qq
      (.of_forall (fun n => (hz (σ n)).2.2.1))
  · exact tendsto_nhds_unique_of_eventuallyEq (K.mul ((G 2).sub (F 0))) pp
      (.of_forall (fun n => (hz (σ n)).2.2.2.1))
  · exact tendsto_nhds_unique_of_eventuallyEq (K.mul ((G 3).sub (F 0))) (pp.add qq)
      (.of_forall (fun n => (hz (σ n)).2.2.2.2.1))
  · intro t ht
    exact le_of_tendsto_of_tendsto (K.mul (tendsto_const_nhds (x := g t-f t)))
      ((tendsto_const_nhds (x := (2 : ℝ))).mul pp)
      (.of_forall (fun n => (hz (σ n)).2.2.2.2.2 t ht))


theorem one_of_strict
    (strict : ∀ (a b : ℝ) (f g : ℝ → ℝ), a < b →
      LipschitzOnWith 1 f (Icc a b) → LipschitzOnWith 1 g (Icc a b) →
      f a = g a → f b = g b → (∀ t ∈ Ioo a b, f t < g t) →
      ∀ k : ℝ, 0 < k → k < 1 → ∃ z : Corners a b, Fits f g k z) :
    SharpProjection := by
  intro a b f g hab hf hg ha hb hi
  let k := fun n : ℕ => 1 - 1/((n:ℝ)+2)
  have hK : Tendsto k atTop (𝓝 1) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_add_atTop_nat 1)
    convert (tendsto_const_nhds (x := (1:ℝ))).sub hz using 1
    · ext n; dsimp [k]; push_cast; ring
    · norm_num
  have ez (n : ℕ) := strict a b f g hab hf hg ha hb hi (k n)
  have ez' (n : ℕ) : ∃ z : Corners a b, Fits f g (k n) z := by
    apply ez n
    · dsimp [k]
      have : 1 / ((n:ℝ)+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · dsimp [k]
      have : 0 < 1 / ((n:ℝ)+2) := by positivity
      linarith
  obtain ⟨z, hz⟩ := compactLimit f g hf.continuousOn hg.continuousOn k hK ez'
  refine ⟨z, ?_, hz⟩
  let t := (a+b)/2
  have ht : t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have bound := hz.2.2.2.2.2 t ⟨ht.1.le, ht.2.le⟩
  linarith [hi t ht]


noncomputable def profile (f g : ℝ → ℝ) (s r : ℝ) := (g (s+r)-f (s-r))/2

private theorem control {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (s r t w : ℝ) :
    |profile f g s r - profile f g t w| ≤
    (K:ℝ) * (|(s+r)-(t+w)| + |(s-r)-(t-w)|)/2 := by
  have A := hg.dist_le_mul (s+r) (t+w)
  have B := hf.dist_le_mul (s-r) (t-w)
  rw [Real.dist_eq,Real.dist_eq] at A B
  set X := g (s+r)-g (t+w)
  set Y := f (s-r)-f (t-w)
  rw [show profile f g s r - profile f g t w = (X-Y)/2 by dsimp [profile,X,Y]; ring,
    abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith only [A,B,abs_sub X Y]

private theorem profileLip {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (s : ℝ) : LipschitzWith K (profile f g s) := by
  apply LipschitzWith.of_dist_le_mul
  intro r w
  rw [Real.dist_eq,Real.dist_eq]
  have e := control hf hg s r s w
  rw [show (s+r)-(s+w)=r-w by ring, show (s-r)-(s-w)=-(r-w) by ring, abs_neg] at e
  linarith

private theorem parameterLip {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (r : ℝ) : LipschitzWith K (fun s => profile f g s r) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq]
  have e := control hf hg s r t r
  rw [show (s+r)-(t+r)=s-t by ring, show (s-r)-(t-r)=s-t by ring] at e
  linarith

/-- Solve the two equations by contraction in the maximum metric on the product. -/
theorem branch {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (hk : K < 1) :
    ∃ (U V : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L U ∧ LipschitzWith L V ∧
      ∀ s, U s = profile f g s (V s) ∧ V s = profile f g s (-U s) := by
  let T (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (profile f g s x.2, profile f g s (-x.1))
  have hT (s : ℝ) : ContractingWith K (T s) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change max (dist _ _) (dist _ _) ≤ (K:ℝ)*max (dist x.1 y.1) (dist x.2 y.2)
    apply max_le
    · exact (profileLip hf hg s).dist_le_mul_of_le (le_max_right _ _)
    · exact (profileLip hf hg s).dist_le_mul_of_le (by rw [dist_neg_neg]; exact le_max_left _ _)
  let Z := fun s => (hT s).fixedPoint (T s)
  let L : ℝ≥0 := ⟨(K:ℝ)/(1-K), div_nonneg K.coe_nonneg (sub_pos.mpr (show (K:ℝ)<1 from hk)).le⟩
  have hZ : LipschitzWith L Z := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have est := (hT s).fixedPoint_lipschitz_in_map (hT t) (C := (K:ℝ)*dist s t) (by
      intro z
      exact max_le ((parameterLip hf hg z.2).dist_le_mul s t)
        ((parameterLip hf hg (-z.1)).dist_le_mul s t))
    change dist (Z s) (Z t) ≤ (K:ℝ)/(1-K)*dist s t
    convert est using 1
    ring
  refine ⟨(fun s => (Z s).1),(fun s => (Z s).2),L,?_,?_,?_⟩
  · exact LipschitzWith.of_dist_le_mul (fun s t => (le_max_left _ _).trans (hZ.dist_le_mul s t))
  · exact LipschitzWith.of_dist_le_mul (fun s t => (le_max_right _ _).trans (hZ.dist_le_mul s t))
  · intro s
    have he : T s (Z s) = Z s := (hT s).fixedPoint_isFixedPt
    exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩


open Asymptotics

private theorem lipO {w : ℝ → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w) (s : ℝ) :
    (fun t => w t-w s) =O[𝓝 s] fun t => t-s :=
  isBigO_iff.mpr ⟨L, .of_forall (fun t => by
    simpa [Real.norm_eq_abs, Real.dist_eq] using hw.dist_le_mul t s)⟩

private theorem centered {A w : ℝ → ℝ} {L : ℝ≥0} {d s : ℝ}
    (hA : HasDerivAt A d (w s)) (hw : LipschitzWith L w) :
    HasDerivAt (fun t => A (w t)-d*w t) 0 s := by
  have hB : HasDerivAt (fun x => A x - d*x) 0 (w s) := by
    simpa using hA.sub ((hasDerivAt_id (w s)).const_mul d)
  rw [hasDerivAt_iff_isLittleO] at hB ⊢
  simp only [smul_zero, sub_zero] at hB ⊢
  exact (hB.comp_tendsto hw.continuous.continuousAt.tendsto).trans_isBigO (lipO hw s)

private theorem centeredProduct {U V : ℝ → ℝ} {L : ℝ≥0}
    (hU : LipschitzWith L U) (hV : LipschitzWith L V) (s : ℝ) :
    HasDerivAt (fun t => (U t-U s)*(V t-V s)) 0 s := by
  have h : Tendsto (fun t => U t - U s) (𝓝 s) (𝓝 0) := by
    simpa using (hU.continuous.continuousAt (x := s)).tendsto.sub (tendsto_const_nhds (x := U s))
  rw [hasDerivAt_iff_isLittleO]
  simpa using ((isLittleO_one_iff ℝ).mpr h).mul_isBigO (lipO hV s)

noncomputable def prim (w : ℝ → ℝ) (v : ℝ) := ∫ t in (0:ℝ)..v, w t

private theorem primDeriv {w : ℝ → ℝ} (hw : Continuous w) (t : ℝ) :
    HasDerivAt (prim w) (w t) t := intervalIntegral.integral_hasDerivAt_right
  (hw.intervalIntegrable 0 t) hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt

noncomputable def energy (f g U V : ℝ → ℝ) (s : ℝ) :=
  prim g (s+V s) - prim g (s-U s) - prim f (s+U s) + prim f (s-V s) - 2*U s*V s

/-- Differentiate along a Lipschitz branch using the vanishing first-order remainders. -/
theorem energyDerivative {f g U V : ℝ → ℝ} {L : ℝ≥0} (hf : Continuous f)
    (hg : Continuous g) (hU : LipschitzWith L U) (hV : LipschitzWith L V) (s : ℝ)
    (h₁ : g (s+V s)-f (s-V s)=2*U s) (h₂ : g (s-U s)-f (s+U s)=2*V s) :
    HasDerivAt (energy f g U V) (g (s+V s)-g (s-U s)-f (s+U s)+f (s-V s)) s := by
  let d := g (s+V s)-g (s-U s)-f (s+U s)+f (s-V s)
  have e₁ := centered (s := s) (w := fun t => t+V t) (primDeriv hg _) (LipschitzWith.id.add hV)
  have e₂ := centered (s := s) (w := fun t => t-U t) (primDeriv hg _) (LipschitzWith.id.sub hU)
  have e₃ := centered (s := s) (w := fun t => t+U t) (primDeriv hf _) (LipschitzWith.id.add hU)
  have e₄ := centered (s := s) (w := fun t => t-V t) (primDeriv hf _) (LipschitzWith.id.sub hV)
  have cross := (centeredProduct hU hV s).const_mul 2
  have deriv := (((((e₁.sub e₂).sub e₃).add e₄).sub cross).add
    ((hasDerivAt_id s).const_mul d)).add (hasDerivAt_const s (2*U s*V s))
  convert deriv using 1
  · ext t
    dsimp [energy, d]
    linear_combination (U t) * h₂ + (V t) * h₁
  · dsimp [d]; ring


private theorem energyIntegral {f g U V : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (s : ℝ) :
    energy f g U V s = 2 * (∫ r in -(U s)..(V s), profile f g s r) - 2*U s*V s := by
  have diff (w : ℝ → ℝ) (hw : Continuous w) (i j : ℝ) :
      prim w j - prim w i = ∫ x in i..j, w x :=
    intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 j)
      (hw.intervalIntegrable 0 i)
  have A : Continuous (fun r => g (s+r)) := hg.comp (continuous_const.add continuous_id)
  have B : Continuous (fun r => f (s-r)) := hf.comp (continuous_const.sub continuous_id)
  rw [show profile f g s = (fun r => (2:ℝ)⁻¹ * (g (s+r)-f (s-r))) by ext; dsimp [profile]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, ← diff f hf, ← diff g hg]
  unfold energy
  ring

private lemma componentPos {u v h k : ℝ} (h₀ : 0 ≤ k) (hk : k < 1) (hh : 0 < h)
    (hu : |u-h| ≤ k*|v|) (hv : |v-h| ≤ k*|u|) : 0 < u := by
  by_contra! hn
  have av : |v| ≤ k*(-u)+h := calc
    |v| = |(v-h)+h| := by ring_nf
    _ ≤ |v-h|+|h| := abs_add_le _ _
    _ ≤ k*(-u)+h := by rw [abs_of_pos hh, ← abs_of_nonpos hn]; linarith
  have hsq : 0 ≤ (1-k)*(1+k) := mul_nonneg (sub_nonneg.mpr hk.le) (by linarith)
  nlinarith only [(abs_le.mp hu).1, mul_le_mul_of_nonneg_left av h₀,
    mul_nonpos_of_nonneg_of_nonpos hsq hn, mul_pos (sub_pos.mpr hk) hh]

private lemma fixedZero {u v k : ℝ} (hk : k < 1)
    (hu : |u| ≤ k*|v|) (hv : |v| ≤ k*|u|) : u=0 ∧ v=0 := by
  have hz : (1-k)*(|u|+|v|) ≤ 0 := by linarith only [hu,hv]
  have he := nonpos_of_mul_nonpos_right hz (sub_pos.mpr hk)
  exact ⟨abs_nonpos_iff.mp (by linarith [abs_nonneg v]),
    abs_nonpos_iff.mp (by linarith [abs_nonneg u])⟩

private theorem inside {a b : ℝ} {f g : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith K g) (hk : K < 1) (he : ∀ t, t ∉ Ioo a b → f t = g t)
    {x y p : ℝ} (hp : 0 < p) (span : |y-x| ≤ p) (rise : g y-f x = p) :
    x ∈ Icc a b ∧ y ∈ Icc a b := by
  have lt : (K:ℝ)*|y-x| < p :=
    (mul_le_mul_of_nonneg_left span K.coe_nonneg).trans_lt
      (mul_lt_of_lt_one_left hp (show (K:ℝ)<1 from hk))
  have cmp (w : ℝ → ℝ) (hw : LipschitzWith K w) : w y-w x < p := by
    have z := hw.dist_le_mul y x
    rw [Real.dist_eq,Real.dist_eq] at z
    exact (le_abs_self _).trans_lt (z.trans_lt lt)
  constructor
  · by_contra h
    have ex := he x (fun hx => h (Ioo_subset_Icc_self hx))
    linarith only [ex, rise, cmp g hg]
  · by_contra h
    have ey := he y (fun hy => h (Ioo_subset_Icc_self hy))
    linarith only [ey, rise, cmp f hf]


private theorem squareFromCritical {a b : ℝ} {f g : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hk : K < 1)
    (he : ∀ t, t ∉ Ioo a b → f t = g t) {s u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : g (s+v)-f (s-v)=2*u) (h₂ : g (s-u)-f (s+u)=2*v)
    (hcrit : g (s+v)-g (s-u)-f (s+u)+f (s-v)=0)
    (hsize : ∀ t ∈ Icc a b, g t - f t ≤ 2*(u+v)) :
    ∃ z : Corners a b, Fits f g 1 z := by
  have hp : 0 < u+v := add_pos hu hv
  have span : |(s-u)-(s-v)| ≤ u+v := abs_le.mpr ⟨by linarith, by linarith⟩
  have span' : |(s+v)-(s+u)| ≤ u+v := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i₀,i₂⟩ := inside hf hg hk he hp span (by linarith : g (s-u)-f (s-v)=u+v)
  obtain ⟨i₁,i₃⟩ := inside hf hg hk he hp span' (by linarith : g (s+v)-f (s+u)=u+v)
  let z : Corners a b := fun i => if i=0 then ⟨s-v,i₀⟩ else if i=1 then ⟨s+u,i₁⟩
    else if i=2 then ⟨s-u,i₂⟩ else ⟨s+v,i₃⟩
  refine ⟨z,?_,?_,?_,?_,?_,?_⟩
  · change s+v=(s+u)-((s-v)-(s-u)); ring
  · change |(s-v)-(s-u)| ≤ (s+u)-(s-v)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change 1*(f (s+u)-f (s-v))=(s-v)-(s-u); linarith
  · change 1*(g (s-u)-f (s-v))=(s+u)-(s-v); linarith
  · change 1*(g (s+v)-f (s-v))=(s+u)-(s-v)+((s-v)-(s-u)); linarith
  · intro t ht
    change 1*(g t-f t) ≤ 2*((s+u)-(s-v)); linarith [hsize t ht]

/-- Maximize the primitive expression and use its derivative to construct the square. -/
theorem strictExtended {a b : ℝ} {f g : ℝ → ℝ} {K : ℝ≥0} (hab : a < b)
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hk : K < 1)
    (he : ∀ t, t ∉ Ioo a b → f t = g t) (hi : ∀ t ∈ Ioo a b, f t < g t) :
    ∃ z : Corners a b, Fits f g 1 z := by
  obtain ⟨U, V, L, hU, hV, hvu⟩ := branch hf hg hk
  have gaps (s : ℝ) :
      g (s+V s)-f (s-V s)=2*U s ∧ g (s-U s)-f (s+U s)=2*V s := by
    have h := hvu s
    simp only [profile,← sub_eq_add_neg,sub_neg_eq_add] at h
    constructor <;> linarith [h.1, h.2]
  have hd (s : ℝ) := energyDerivative hf.continuous hg.continuous hU hV s (gaps s).1 (gaps s).2
  have lip (s : ℝ) :
      |U s-profile f g s 0| ≤ K*|V s| ∧ |V s-profile f g s 0| ≤ K*|U s| := by
    constructor
    · calc
        |U s-profile f g s 0| = |profile f g s (V s)-profile f g s 0| := by rw [← (hvu s).1]
        _ ≤ _ := by simpa [Real.dist_eq] using (profileLip hf hg s).dist_le_mul (V s) 0
    · calc
        |V s-profile f g s 0| = |profile f g s (-U s)-profile f g s 0| := by rw [← (hvu s).2]
        _ ≤ _ := by simpa [Real.dist_eq] using (profileLip hf hg s).dist_le_mul (-U s) 0
  have off (s : ℝ) (hs : s ∉ Ioo a b) : U s=0 ∧ V s=0 := by
    have h := lip s
    simp only [profile,add_zero,sub_zero,he s hs,sub_self,zero_div] at h
    exact fixedZero (show (K:ℝ)<1 from hk) h.1 h.2
  have pos (s : ℝ) (hs : s ∈ Ioo a b) : 0<U s ∧ 0<V s := by
    have hpos : 0 < profile f g s 0 := by
      simpa [profile] using div_pos (sub_pos.mpr (hi s hs)) (show (0:ℝ)<2 by norm_num)
    exact ⟨componentPos K.coe_nonneg hk hpos (lip s).1 (lip s).2,
      componentPos K.coe_nonneg hk hpos (lip s).2 (lip s).1⟩
  have nonneg (s : ℝ) : 0≤U s ∧ 0≤V s := by
    by_cases h : s ∈ Ioo a b
    · exact ⟨(pos s h).1.le,(pos s h).2.le⟩
    · simp [(off s h).1,(off s h).2]
  have hH (s : ℝ) :
      ((g s-f s)/2)^2 ≤ energy f g U V s ∧ energy f g U V s ≤ (U s+V s)^2 := by
    rw [energyIntegral hf.continuous hg.continuous]
    simpa only [profile,add_zero,sub_zero] using potentialBounds (profile f g s)
      ((profileLip hf hg s).weaken hk.le) (nonneg s).1 (nonneg s).2 (hvu s).2.symm (hvu s).1.symm
  have hcont : Continuous (energy f g U V) := continuous_iff_continuousAt.mpr
    (fun s => (hd s).continuousAt)
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hab.le⟩ hcont.continuousOn
  let t := (a+b)/2
  have ht : t∈Ioo a b := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have hposH : 0 < energy f g U V s := calc
    0 < ((g t-f t)/2)^2 := sq_pos_of_pos (div_pos (sub_pos.mpr (hi t ht)) (by norm_num))
    _ ≤ energy f g U V t := (hH t).1
    _ ≤ _ := hmax (Ioo_subset_Icc_self ht)
  have hs' : s∈Ioo a b := by
    by_cases hmem : s ∈ Ioo a b
    · exact hmem
    · obtain ⟨zu,zv⟩ := off s hmem
      have hh := (hH s).2
      rw [zu,zv] at hh
      exfalso
      linarith
  have hcrit := (hmax.isLocalMax (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt_eq_zero (hd s)
  apply squareFromCritical hf hg hk he (pos s hs').1 (pos s hs').2 (gaps s).1 (gaps s).2 hcrit
  intro r hr
  have hle : ((g r-f r)/2)^2 ≤ (U s+V s)^2 :=
    (hH r).1.trans ((hmax hr).trans (hH s).2)
  have hr' : 0 ≤ (g r-f r)/2 := by
    by_cases h : r∈Ioo a b
    · exact div_nonneg (sub_nonneg.mpr (hi r h).le) (by norm_num)
    · simp [he r h]
  linarith [(sq_le_sq₀ hr' (add_nonneg (nonneg s).1 (nonneg s).2)).mp hle]


/-- Extend by clamping, apply the result for each strict scaling, and pass to the limit. -/
theorem sharpProjection : SharpProjection := by
  apply one_of_strict
  intro a b f g hab hf hg ha hb hi k hk hk'
  let K : ℝ≥0 := ⟨k,hk.le⟩
  let clamp := projIcc a b hab.le
  let F := fun x : ℝ => k*f (clamp x)
  let G := fun x : ℝ => k*g (clamp x)
  have global (w : ℝ → ℝ) (hw : LipschitzOnWith 1 w (Icc a b)) :
      LipschitzWith K (fun x => k*w (clamp x)) := by
    have base : LipschitzWith 1 (fun x => w (clamp x)) := by
      simpa only [mul_one] using hw.to_restrict.comp (LipschitzWith.projIcc hab.le)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have B := base.dist_le_mul s t
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at B
    change |k*w (clamp s)-k*w (clamp t)| ≤ k*|s-t|
    rw [← mul_sub,abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left B hk.le
  have same (x : ℝ) (hx : x ∉ Ioo a b) : F x=G x := by
    by_cases h : x≤a
    · simp [F,G,clamp,projIcc_of_le_left hab.le h,ha]
    · have h' : b≤x := by by_contra! hx'; exact hx ⟨lt_of_not_ge h,hx'⟩
      simp [F,G,clamp,projIcc_of_right_le hab.le h',hb]
  have F_on (x : ℝ) (hx : x∈Icc a b) : F x=k*f x := by
    simp [F,clamp,projIcc_of_mem hab.le hx]
  have G_on (x : ℝ) (hx : x∈Icc a b) : G x=k*g x := by
    simp [G,clamp,projIcc_of_mem hab.le hx]
  have order (x : ℝ) (hx : x∈Ioo a b) : F x<G x := by
    rw [F_on x (Ioo_subset_Icc_self hx), G_on x (Ioo_subset_Icc_self hx)]
    exact mul_lt_mul_of_pos_left (hi x hx) hk
  obtain ⟨z,hz⟩ := strictExtended hab (global f hf) (global g hg) (show K<1 from hk') same order
  have A (i : Fin 4) := F_on (X z i) (z i).2
  have B (i : Fin 4) := G_on (X z i) (z i).2
  change Fits F G 1 z at hz
  refine ⟨z,hz.1,hz.2.1,?_,?_,?_,?_⟩
  · simpa only [A, one_mul, mul_sub] using hz.2.2.1
  · simpa only [A, B, one_mul, mul_sub] using hz.2.2.2.1
  · simpa only [A, B, one_mul, mul_sub] using hz.2.2.2.2.1
  · intro t ht
    simpa only [F_on t ht, G_on t ht, one_mul, mul_sub] using hz.2.2.2.2.2 t ht


def tent (k x : ℝ) := 1-k*|x|

def OnTent (k x y : ℝ) : Prop := 0 ≤ tent k x ∧ (y= -tent k x ∨ y=tent k x)

def DrawsSquare (onCurve : ℝ → ℝ → Prop) (x y p q : ℝ) : Prop :=
  onCurve x y ∧ onCurve (x+p) (y+q) ∧ onCurve (x-q) (y+p) ∧ onCurve (x+p-q) (y+p+q)

private theorem tentLip {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    |tent k x-tent k y| ≤ k*|x-y| := by
  rw [show tent k x-tent k y= -(k*(|x|-|y|)) by unfold tent; ring,
    abs_neg,abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hk

private theorem forcedEdge {k x y X Y : ℝ} (hk : 0 ≤ k) (p₀ : OnTent k x y)
    (p₁ : OnTent k X Y) (tall : k*|X-x| < Y-y) : y= -tent k x ∧ Y=tent k X := by
  have h := abs_le.mp (tentLip hk X x)
  rcases p₀ with ⟨h₀,e₀|e₀⟩ <;> rcases p₁ with ⟨h₁,e₁|e₁⟩
  all_goals constructor <;> linarith [h.1,h.2]

private theorem tentFlat {k x y p q : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hp : 0 < p) (hq : |q| ≤ p) (draw : DrawsSquare (OnTent k) x y p q) :
    q=0 ∧ (1+k)*p=2 := by
  rcases draw with ⟨A,B,C,D⟩
  have hq' : k*|q| < p := (mul_le_mul_of_nonneg_left hq hk.le).trans_lt
    (mul_lt_of_lt_one_left hp hk')
  obtain ⟨hA,hC⟩ := forcedEdge hk.le A C (by simpa using hq')
  obtain ⟨hB,hD⟩ := forcedEdge hk.le B D (by
    rw [show x+p-q-(x+p)= -q by ring,abs_neg]; linarith)
  have a := tentLip hk.le x (x-q)
  have b := tentLip hk.le (x+p-q) (x+p)
  rw [show x-(x-q)=q by ring] at a
  rw [show x+p-q-(x+p)= -q by ring, abs_neg] at b
  have e : 2*q = (tent k x-tent k (x-q))+(tent k (x+p-q)-tent k (x+p)) := by linarith
  have eq : q=0 := by
    have eq' := abs_add_le (tent k x-tent k (x-q)) (tent k (x+p-q)-tent k (x+p))
    rw [← e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at eq'
    apply abs_nonpos_iff.mp
    apply nonpos_of_mul_nonpos_right (a := 1-k) _ (sub_pos.mpr hk')
    linarith only [eq',a,b]
  subst q
  simp only [add_zero,sub_zero] at hA hB hC hD
  have len : k*|x+p|=k*|x| := by unfold tent at *; linarith
  have shapes := abs_eq_abs.mp (mul_left_cancel₀ hk.ne' len)
  rcases shapes with h|h
  · linarith
  · have hx : x≤0 := by linarith
    unfold tent at hA hC
    rw [abs_of_nonpos hx] at hA hC
    constructor
    · rfl
    · linear_combination hC - hA + k*h

private theorem rotate {onCurve : ℝ → ℝ → Prop} {x y p q : ℝ}
    (h : DrawsSquare onCurve x y p q) :
    DrawsSquare onCurve (x+p) (y+q) (-q) p := by
  rcases h with ⟨a,b,c,d⟩
  refine ⟨b,?_,?_,?_⟩
  · convert d using 1
    ring
  · convert a using 1 <;> ring
  · convert c using 1 <;> ring

/-- Every nondegenerate square on the two tents has squared sidelength 4 / (1+k)^2. -/
theorem tentAllOrientations {k x y p q : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hne : 0 < p^2+q^2) (h : DrawsSquare (OnTent k) x y p q) :
    (p^2+q^2)*(1+k)^2=4 := by
  have flat {X Y P Q : ℝ} (d : DrawsSquare (OnTent k) X Y P Q)
      (h₁ : 0<P) (h₂ : |Q| ≤ P) : (P^2+Q^2)*(1+k)^2=4 := by
    obtain ⟨rfl, hh⟩ := tentFlat hk hk' h₁ h₂ d
    calc
      (P^2+(0:ℝ)^2)*(1+k)^2 = ((1+k)*P)^2 := by ring
      _ = 4 := by rw [hh]; norm_num
  have dom {u v : ℝ} (habs : |v| ≤ |u|) (hne' : 0 < u^2+v^2) : u≠0 := by
    intro e
    rw [e,abs_zero,abs_nonpos_iff] at habs
    rw [e,habs] at hne'
    norm_num at hne'
  by_cases ord : |q| ≤ |p|
  · rcases lt_or_gt_of_ne (dom ord hne) with neg|pos
    · have h' := flat (rotate (rotate h)) (neg_pos.mpr neg)
        (by simpa [abs_of_neg neg] using ord)
      simpa using h'
    · exact flat h pos (by simpa [abs_of_pos pos] using ord)
  · have ord' := (lt_of_not_ge ord).le
    rcases lt_or_gt_of_ne (dom ord' (by linarith : 0<q^2+p^2)) with neg|pos
    · have h' := flat (rotate h) (neg_pos.mpr neg) (by simpa [abs_of_neg neg] using ord')
      simpa [add_comm] using h'
    · have h' := flat (rotate (rotate (rotate h))) (by simpa using pos)
        (by simpa [abs_of_pos pos] using ord')
      simpa [add_comm] using h'


def OnGraphs (a b : ℝ) (f g : ℝ → ℝ) (x y : ℝ) : Prop :=
  x ∈ Icc a b ∧ (y=f x ∨ y=g x)

/-- An inscribed square with its horizontal projection and Euclidean sidelength bounds. -/
theorem euclideanSquare {a b : ℝ} {f g : ℝ → ℝ} (hab : a<b)
    (hf : LipschitzOnWith 1 f (Icc a b)) (hg : LipschitzOnWith 1 g (Icc a b))
    (ha : f a=g a) (hb : f b=g b) (hi : ∀ t∈Ioo a b, f t<g t) :
    ∃ x y p q : ℝ, 0<p ∧ |q|≤p ∧ DrawsSquare (OnGraphs a b f g) x y p q ∧
      (∀ t∈Icc a b, g t-f t≤2*p) ∧ (∀ t∈Icc a b, (g t-f t)/2≤Real.sqrt (p^2+q^2)) := by
  obtain ⟨z,hp,hz⟩ := sharpProjection a b f g hab hf hg ha hb hi
  rcases hz with ⟨hX,hq,e₁,e₂,e₃,sz⟩
  simp only [one_mul] at e₁ e₂ e₃ sz
  have x₁ : X z 0+P z=X z 1 := by unfold P; ring
  have x₂ : X z 0-Q z=X z 2 := by unfold Q; ring
  have x₃ : X z 0+P z-Q z=X z 3 := by rw [x₁,hX]
  refine ⟨X z 0, f (X z 0), P z, Q z,hp,hq,?_,sz,?_⟩
  · refine ⟨⟨(z 0).2,Or.inl rfl⟩,?_,?_,?_⟩
    · rw [x₁]; exact ⟨(z 1).2, Or.inl (by linarith)⟩
    · rw [x₂]; exact ⟨(z 2).2, Or.inr (by linarith)⟩
    · rw [x₃]; exact ⟨(z 3).2, Or.inr (by linarith)⟩
  · intro t ht
    have hside : P z ≤ Real.sqrt ((P z)^2+(Q z)^2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    linarith [sz t ht]

private theorem tent_domain {k : ℝ} (hk : 0 < k) (x : ℝ) :
    0 ≤ tent k x ↔ x ∈ Icc (-k⁻¹) k⁻¹ := by
  have h : k*|x|≤1 ↔ |x|≤k⁻¹ := by
    calc
      k*|x|≤1 ↔ k*|x|≤k*k⁻¹ := by rw [mul_inv_cancel₀ hk.ne']
      _ ↔ |x|≤k⁻¹ := mul_le_mul_left hk
  exact (sub_nonneg.trans h).trans abs_le

def Admissible (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  a<b ∧ LipschitzOnWith 1 f (Icc a b) ∧ LipschitzOnWith 1 g (Icc a b) ∧
    f a=g a ∧ f b=g b ∧ (∀ t∈Ioo a b, f t<g t)

theorem tentAdmissible {k : ℝ} (hk : 0<k) (hk' : k<1) :
    Admissible (-k⁻¹) k⁻¹ (fun x => -tent k x) (tent k) ∧
      0∈Icc (-k⁻¹) k⁻¹ ∧ tent k 0 - (-tent k 0)=2 ∧
      ∀ t : ℝ, tent k t-(-tent k t)≤2 := by
  have hpos := inv_pos.mpr hk
  have hL : LipschitzWith 1 (tent k) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa [Real.dist_eq] using (tentLip hk.le s t).trans
      (mul_le_of_le_one_left (abs_nonneg (s-t)) hk'.le)
  have hN : LipschitzWith 1 (fun x => -tent k x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hL.dist_le_mul x y
  refine ⟨⟨by linarith, hN.lipschitzOnWith, hL.lipschitzOnWith, ?_, ?_, ?_⟩,
    ⟨by linarith,hpos.le⟩, by norm_num [tent], ?_⟩
  · simp [tent, abs_of_pos hpos, hk.ne']
  · simp [tent, abs_of_pos hpos, hk.ne']
  · intro t ht
    have e := mul_lt_mul_of_pos_left (abs_lt.mpr ht) hk
    rw [mul_inv_cancel₀ hk.ne'] at e
    change -(1-k*|t|)<1-k*|t|
    linarith
  · intro t
    unfold tent
    linarith [mul_nonneg hk.le (abs_nonneg t)]

/-- For every larger coefficient, an admissible pair defeats that bound at every orientation. -/
theorem optimal {c : ℝ} (hc : 1/2<c) :
    ∃ (a b : ℝ) (f g : ℝ → ℝ), Admissible a b f g ∧ 0∈Icc a b ∧
      g 0-f 0=2 ∧ (∀ t∈Icc a b, g t-f t≤2) ∧
      ∀ x y p q : ℝ, 0<p^2+q^2 → DrawsSquare (OnGraphs a b f g) x y p q →
        Real.sqrt (p^2+q^2)<2*c := by
  let k := (2*c)⁻¹
  have hc' : 1<2*c := by linarith
  have hk : 0<k := inv_pos.mpr (by linarith)
  have hk' : k<1 := (inv_lt_one₀ (by linarith : 0<2*c)).mpr hc'
  have mulK : (2*c)*k=1 := mul_inv_cancel₀ (by linarith)
  obtain ⟨adm,zeroIn,atzero,cap⟩ := tentAdmissible hk hk'
  refine ⟨-k⁻¹,k⁻¹,(fun t => -tent k t),tent k,adm,zeroIn,atzero,(fun t _ => cap t),?_⟩
  intro x y p q hn D
  have conv {x y : ℝ} (h : OnGraphs (-k⁻¹) k⁻¹ (fun t => -tent k t) (tent k) x y) :
      OnTent k x y := ⟨(tent_domain hk x).mpr h.1,h.2⟩
  have drawing : DrawsSquare (OnTent k) x y p q := ⟨conv D.1,conv D.2.1,conv D.2.2.1,conv D.2.2.2⟩
  have len := tentAllOrientations hk hk' hn drawing
  have h₂ : 2 < (2*c)*(1+k) := by linarith only [mulK,hc']
  have cmp := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤2) (by linarith : (0:ℝ)≤(2*c)*(1+k))).mpr h₂
  rw [mul_pow] at cmp
  apply (Real.sqrt_lt' (by linarith : 0<2*c)).mpr
  apply (mul_lt_mul_right (sq_pos_of_pos (by linarith : 0<1+k))).mp
  linarith only [cmp,len]


/-- The same conclusion with functions genuinely defined on the closed interval. -/
theorem intervalProjection {a b : ℝ} (hab : a<b) (f g : Icc a b → ℝ)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (ha : f ⟨a,left_mem_Icc.mpr hab.le⟩ = g ⟨a,left_mem_Icc.mpr hab.le⟩)
    (hb : f ⟨b,right_mem_Icc.mpr hab.le⟩ = g ⟨b,right_mem_Icc.mpr hab.le⟩)
    (hi : ∀ t : Icc a b, a<(t:ℝ) → (t:ℝ)<b → f t<g t) :
    ∃ z : Corners a b, 0<P z ∧ |Q z|≤P z ∧ X z 3=X z 1-Q z ∧
    f (z 1)-f (z 0)=Q z ∧ g (z 2)-f (z 0)=P z ∧
    g (z 3)-f (z 0)=P z+Q z ∧ ∀ t : Icc a b, g t-f t≤2*P z := by
  let clamp := projIcc a b hab.le
  let F := f ∘ clamp
  let G := g ∘ clamp
  have lift (w : Icc a b → ℝ) (hw : LipschitzWith 1 w) :
      LipschitzWith 1 (w ∘ clamp) := by
    simpa only [mul_one] using hw.comp (LipschitzWith.projIcc hab.le)
  have proj (t : Icc a b) : clamp (t:ℝ)=t := projIcc_of_mem hab.le t.2
  have he₀ : F a=G a := by simpa [F,G,clamp] using ha
  have he₁ : F b=G b := by simpa [F,G,clamp] using hb
  have order (t : ℝ) (ht : t∈Ioo a b) : F t<G t := by
    simpa [F,G,clamp,projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)] using
      hi ⟨t,Ioo_subset_Icc_self ht⟩ ht.1 ht.2
  obtain ⟨z,hp,hx,hq,e₁,e₂,e₃,sz⟩ := sharpProjection a b F G hab
    (lift f hf).lipschitzOnWith (lift g hg).lipschitzOnWith he₀ he₁ order
  refine ⟨z,hp,hq,hx,?_,?_,?_,?_⟩
  · simpa [F,X,proj] using e₁
  · simpa [F,G,X,proj] using e₂
  · simpa [F,G,X,proj] using e₃
  · intro t; simpa [F,G,proj] using sz (t:ℝ) t.2

/-- Any two nonzero perpendicular, equal-length Euclidean side vectors differ
by a positive or negative quarter-turn. -/
theorem quarterTurn {p q r t : ℝ} (hn : 0 < p^2+q^2) (perp : p*r+q*t=0)
    (len : r^2+t^2=p^2+q^2) : (r = -q ∧ t = p) ∨ (r = q ∧ t = -p) := by
  let n := p^2+q^2
  let d := p*t-q*r
  have H : d^2=n^2 := calc
    d^2 = n*(r^2+t^2)-(p*r+q*t)^2 := by dsimp [d,n]; ring
    _ = n^2 := by rw [perp,len]; dsimp [n]; ring
  have R : n*r = -q*d := calc
    n*r = p*(p*r+q*t)-q*d := by dsimp [n,d]; ring
    _ = -q*d := by rw [perp]; ring
  have T : n*t = p*d := calc
    n*t = q*(p*r+q*t)+p*d := by dsimp [n,d]; ring
    _ = p*d := by rw [perp]; ring
  have nz : n≠0 := hn.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with e|e <;> rw [e] at R T
  · exact Or.inl ⟨mul_left_cancel₀ nz (by linarith only [R]),mul_left_cancel₀ nz (by linarith only [T])⟩
  · exact Or.inr ⟨mul_left_cancel₀ nz (by linarith only [R]),mul_left_cancel₀ nz (by linarith only [T])⟩


theorem verticesOfPerpendicularSides {S : ℝ → ℝ → Prop} {x y p q r t : ℝ}
    (hn : 0<p^2+q^2) (perp : p*r+q*t=0) (len : r^2+t^2=p^2+q^2)
    (A : S x y) (B : S (x+p) (y+q)) (C : S (x+r) (y+t))
    (D : S (x+p+r) (y+q+t)) : ∃ X Y, DrawsSquare S X Y p q := by
  rcases quarterTurn hn perp len with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨x,y,A,B,?_,?_⟩
    · simpa only [sub_eq_add_neg] using C
    · convert D using 1
      ring
  · refine ⟨x+r,y+(-p),C,?_,?_,?_⟩
    · convert D using 1 <;> ring
    · convert A using 1 <;> ring
    · convert B using 1 <;> ring


/-- The attained maximum gap, its horizontal half-gap bound, and the Euclidean square. -/
theorem maxGapSquare {a b : ℝ} {f g : ℝ → ℝ} (hab : a<b)
    (hf : LipschitzOnWith 1 f (Icc a b)) (hg : LipschitzOnWith 1 g (Icc a b))
    (ha : f a=g a) (hb : f b=g b) (hi : ∀ t∈Ioo a b, f t<g t) :
    ∃ T∈Icc a b, IsMaxOn (fun t => g t-f t) (Icc a b) T ∧
      ∃ x y p q : ℝ, 0<p ∧ |q|≤p ∧ DrawsSquare (OnGraphs a b f g) x y p q ∧
        (g T-f T)/2 ≤ p ∧ (g T-f T)/2 ≤ Real.sqrt (p^2+q^2) := by
  obtain ⟨T,hT,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a,left_mem_Icc.mpr hab.le⟩ (hg.continuousOn.sub hf.continuousOn)
  obtain ⟨x,y,p,q,hp,hq,shape,bound,side⟩ := euclideanSquare hab hf hg ha hb hi
  exact ⟨T,hT,hmax,x,y,p,q,hp,hq,shape,by linarith [bound T hT],side T hT⟩

#print axioms maxGapSquare
#print axioms intervalProjection
#print axioms euclideanSquare
#print axioms tentAllOrientations
#print axioms verticesOfPerpendicularSides
#print axioms optimal

end SquarePeg1127
