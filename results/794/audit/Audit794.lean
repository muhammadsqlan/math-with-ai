/- Open Math Chat 794. Independent audit, 30 November 2026.
   Lean 4.19.0. The cosine derivative argument specializes mathlib's
   Analysis/SpecialFunctions/Trigonometric/Deriv.lean (Apache-2.0). -/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section
namespace Triangle794

private theorem intId (a b : ℝ) :
    (∫ t in a..b, t) = b ^ 2 / 2 - a ^ 2 / 2 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 2 / 2)
  · intro t ht
    convert ((hasDerivAt_id t).pow 2).div_const (2 : ℝ) using 1
    simp
  · exact continuous_id.intervalIntegrable _ _

private theorem onLeft (s a b : ℝ) (hab : a ≤ b) (hb : b ≤ s) :
    (∫ t in a..b, |s - t|) = (b-a)*s - (b^2/2-a^2/2) := by
  calc
    _ = ∫ t in a..b, s - t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact abs_of_nonneg (sub_nonneg.mpr (ht.2.trans hb))
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => s) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable a b)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, intId]

private theorem onRight (s a b : ℝ) (hab : a ≤ b) (ha : s ≤ a) :
    (∫ t in a..b, |s - t|) = (b^2/2-a^2/2) - (b-a)*s := by
  calc
    _ = ∫ t in a..b, t - s := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      change |s-t| = t-s
      rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans ht.1))]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => s)
        (continuous_id.intervalIntegrable a b) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, intId]

theorem chord_inside (s : ℝ) (hl : -1 ≤ s) (hr : s ≤ 1) :
    (∫ t in (-1 : ℝ)..1, |s - t|) = 1 + s^2 := by
  have hc : Continuous (fun t : ℝ => |s-t|) := (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) s) (hc.intervalIntegrable s 1),
    onLeft s (-1) s hl le_rfl, onRight s s 1 hr le_rfl]
  ring

theorem chord_majorant (s : ℝ) :
    (∫ t in (-1 : ℝ)..1, |s - t|) ≤ 1 + s^2 := by
  by_cases hl : s ≤ -1
  · rw [onRight s (-1) 1 (by norm_num) hl]
    nlinarith [sq_nonneg (s+1)]
  by_cases hr : 1 ≤ s
  · rw [onLeft s (-1) 1 (by norm_num) hr]
    nlinarith [sq_nonneg (s-1)]
  exact (chord_inside s (le_of_not_ge hl) (le_of_not_ge hr)).le

theorem orthogonal_chord_bound (a b θ : ℝ) :
    (∫ t in (-1 : ℝ)..1, |(a*Real.cos θ + b*Real.sin θ)-t|) +
    (∫ t in (-1 : ℝ)..1, |(-a*Real.sin θ + b*Real.cos θ)-t|) ≤ 2+a^2+b^2 := by
  have hrot :
      (a*Real.cos θ + b*Real.sin θ)^2 + (-a*Real.sin θ+b*Real.cos θ)^2 = a^2+b^2 := by
    calc
      _ = (a^2+b^2)*(Real.sin θ ^ 2+Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith [chord_majorant (a*Real.cos θ + b*Real.sin θ),
            chord_majorant (-a*Real.sin θ + b*Real.cos θ)]

theorem mixed_conclusion {B M A : ℝ} (hB : 0 < B) (hM : 0 ≤ M)
    (hmajor : M ≤ B) (hmixed : B^2*A ≤ M^3) : A ≤ B := by
  apply (mul_le_mul_left (sq_pos_of_pos hB)).mp
  calc
    B^2*A ≤ M^3 := hmixed
    _ ≤ B^3 := pow_le_pow_left₀ hM hmajor 3
    _ = B^2*B := by ring

abbrev Plane := ℝ × ℝ
def area (x y z : Plane) : ℝ :=
  |(y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)| / 2

theorem chord_area (c h w v : ℝ) (hh : 0 ≤ h) :
    area (c,-h) (c,h) (w,v) = h * |w-c| := by
  change |(c-c)*(v- -h) - (h- -h)*(w-c)| / 2 = h * |w-c|
  rw [show (c-c)*(v- -h) - (h- -h)*(w-c) = -(2*h*(w-c)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hh)]
  ring

def squaredDist (x y : Plane) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2
def mixed (P Q R : Measure Plane) : ℝ :=
  ∫ x, ∫ y, ∫ z, area x y z ∂R ∂Q ∂P
def pairMoment (P : Measure Plane) : ℝ :=
  ∫ x, ∫ y, squaredDist x y ∂P ∂P

def Registered : Prop :=
  ∀ (P : Measure Plane), IsProbabilityMeasure P →
    Integrable (fun x : Plane => x.1^2 + x.2^2) P →
    0 < pairMoment P → mixed P P P ≤ (3 / (4 * Real.pi)) * pairMoment P

def circleLaw (c : Plane) (r : ℝ) : Measure Plane :=
  Measure.map (fun θ : ℝ => (c.1+r*Real.cos θ, c.2+r*Real.sin θ))
    ((ENNReal.ofReal ((2*Real.pi)⁻¹)) • volume.restrict (Ico (0:ℝ) (2*Real.pi)))

def EqualityCases : Prop :=
  ∀ (P : Measure Plane), IsProbabilityMeasure P →
    Integrable (fun x : Plane => x.1^2 + x.2^2) P → 0 < pairMoment P →
    (mixed P P P = (3 / (4 * Real.pi)) * pairMoment P ↔
      ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ P = circleLaw c r)

#print axioms orthogonal_chord_bound
#print axioms chord_area
#print axioms chord_inside
#print axioms chord_majorant
#print axioms mixed_conclusion
end Triangle794

/- Circle measure, radius, and lifted determinant. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794

abbrev ang := ENNReal.ofReal ((2 * Real.pi)⁻¹) •
  (volume.restrict (Ico (0 : ℝ) (2 * Real.pi)))
abbrev point (c : Plane) (r θ : ℝ) : Plane :=
  (c.1 + r * Real.cos θ, c.2 + r * Real.sin θ)

private theorem contPoint (c : Plane) (r : ℝ) : Continuous (point c r) :=
  (continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
    (continuous_const.add (continuous_const.mul Real.continuous_sin))

theorem circle_probability (c : Plane) (r : ℝ) : IsProbabilityMeasure (circleLaw c r) := by
  constructor
  change (Measure.map (point c r) ang) univ = 1
  rw [Measure.map_apply (contPoint c r).measurable MeasurableSet.univ]
  simp only [preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem circle_radius_ae (c : Plane) (r : ℝ) :
    ∀ᵐ x ∂circleLaw c r, squaredDist x c = r^2 := by
  apply (ae_map_iff (contPoint c r).aemeasurable
    (measurableSet_eq_fun (by unfold squaredDist; fun_prop) measurable_const)).2
  apply Eventually.of_forall
  intro θ
  change (c.1+r*Real.cos θ-c.1)^2 + (c.2+r*Real.sin θ-c.2)^2 = r^2
  nlinarith only [show (c.1+r*Real.cos θ-c.1)^2 + (c.2+r*Real.sin θ-c.2)^2 =
    r^2*(Real.sin θ^2+Real.cos θ^2) by ring,
    congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq θ)]

theorem circle_radius_moment (c : Plane) (r : ℝ) :
    (∫ x, squaredDist x c ∂circleLaw c r) = r^2 := by
  letI := circle_probability c r
  rw [integral_congr_ae (circle_radius_ae c r)]
  simp

theorem circle_integral (c : Plane) (r : ℝ) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂circleLaw c r) =
      (2*Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2*Real.pi, f (point c r θ) := by
  change (∫ x, f x ∂(Measure.map (point c r) ang)) = _
  rw [integral_map (contPoint c r).aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    setIntegral_congr_set (μ := volume) Ico_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by positivity)]

theorem lift_det (x y z : Plane) :
    |(!![(1 : ℝ), 1, 1; x.1, y.1, z.1; x.2, y.2, z.2]).det| =
      2 * area x y z := by
  rw [Matrix.det_fin_three]
  simp [area, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring_nf

end Triangle794

/- The double-angle representation and the one-dimensional substitution. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794
open intervalIntegral

private theorem shift_period {f : ℝ → ℝ} (L d : ℝ) (hf : Continuous f)
    (hp : ∀ t, f (t+L) = f t) : (∫ t in (0:ℝ)..L, f (t+d)) = ∫ t in (0:ℝ)..L, f t := by
  rw [integral_comp_add_right, zero_add, add_comm L d]
  have q := integral_comp_add_right (a := 0) (b := d) f L
  simp only [zero_add, hp] at q
  linarith [integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) (0:ℝ) d)
    (hf.intervalIntegrable d (d+L)), integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (0:ℝ) L) (hf.intervalIntegrable L (d+L))]

private theorem rect_swap {f : ℝ → ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..A, ∫ y in (0:ℝ)..B, f x y) =
      ∫ y in (0:ℝ)..B, ∫ x in (0:ℝ)..A, f x y := by
  simp only [integral_of_le hA, integral_of_le hB]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hh : IntegrableOn f.uncurry (Icc 0 A ×ˢ Icc 0 B) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hh.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem independent_angles_integral {f : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : Continuous f.uncurry) (h₁ : ∀ a b, f (a+L) b = f a b)
    (h₂ : ∀ a b, f a (b+L) = f a b) :
    (∫ a in (0:ℝ)..L, ∫ b in (0:ℝ)..L, f a b) =
      2 * ∫ θ in (0:ℝ)..L, ∫ g in (0:ℝ)..L/2, f (θ-g) (θ+g) := by
  have comp {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
      Continuous (fun t => f (p t) (q t)) := hf.comp (hp.prodMk hq)
  have one (a : ℝ) : (∫ b in (0:ℝ)..L, f a b) =
      2 * ∫ g in (0:ℝ)..L/2, f a (2*g+a) := by
    rw [← shift_period (f := f a) L a (comp continuous_const continuous_id) (h₂ a)]
    have u := integral_comp_mul_left (a := 0) (b := L/2) (fun t => f a (t+a))
      (by norm_num : (2:ℝ) ≠ 0)
    simp only [mul_zero, show (2:ℝ)*(L/2)=L by ring, smul_eq_mul] at u
    linarith
  have two (g : ℝ) : (∫ a in (0:ℝ)..L, f a (2*g+a)) =
      ∫ θ in (0:ℝ)..L, f (θ-g) (θ+g) := by
    have z := shift_period (f := fun θ => f (θ-g) (θ+g)) L g (comp (by fun_prop) (by fun_prop))
      (by intro t; simp only [show t+L-g=t-g+L by ring, show t+L+g=t+g+L by ring, h₁, h₂])
    simpa only [add_sub_cancel_right, show ∀ t : ℝ, t+g+g=2*g+t by intro; ring] using z
  simp_rw [one]
  rw [intervalIntegral.integral_const_mul, rect_swap hL (by linarith : 0 ≤ L/2)
    (show Continuous (Function.uncurry (fun a g => f a (2*g+a))) from
      hf.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_fst : Continuous (fun p : ℝ × ℝ => 2*p.2+p.1))))]
  simp_rw [two]
  rw [rect_swap (by linarith : 0 ≤ L/2) hL
    (show Continuous (Function.uncurry (fun g θ => f (θ-g) (θ+g))) from
      hf.comp ((continuous_snd.sub continuous_fst).prodMk (continuous_snd.add continuous_fst)))]

private theorem cos_derivative (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x := by
  have d : HasStrictDerivAt Complex.cos (-Complex.sin (x : ℂ)) (x : ℂ) := by
    simp only [Complex.sin, div_eq_mul_inv, neg_mul_eq_neg_mul]
    convert (((hasStrictDerivAt_id (x : ℂ)).mul_const Complex.I).cexp.add
      ((hasStrictDerivAt_id (x : ℂ)).neg.mul_const Complex.I).cexp).mul_const (2 : ℂ)⁻¹ using 1
    simp only [Function.comp, id]
    ring
  exact d.real_of_complex.hasDerivAt

theorem chord_substitution (q : ℝ) :
    (∫ g in (0:ℝ)..Real.pi, Real.sin g * |q - Real.cos g|) =
      ∫ s in (-1:ℝ)..1, |q-s| := by
  let f := fun s : ℝ => |q-s|
  have hc : Continuous f := (continuous_const.sub continuous_id).abs
  have prim (b : ℝ) : HasDerivAt (fun u => ∫ s in (-1:ℝ)..u, f s) (f b) b :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have D (x : ℝ) : HasDerivAt (fun t => -(∫ s in (-1:ℝ)..Real.cos t, f s))
      (Real.sin x * |q - Real.cos x|) x := by
    convert ((prim (Real.cos x)).comp x (cos_derivative x)).neg using 1
    dsimp [f]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => D t)
    ((Real.continuous_sin.mul (continuous_const.sub Real.continuous_cos).abs).intervalIntegrable _ _)]
  simp [f]

#print axioms independent_angles_integral
#print axioms chord_substitution
end Triangle794

/- Angular projection integrals and the two-circle kernel. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794

private abbrev L := 2 * Real.pi
private abbrev unit := circleLaw (0,0) 1
private abbrev u (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)
private def pr (x : Plane) (θ : ℝ) : ℝ := x.1 * Real.cos θ + x.2 * Real.sin θ
private def radius2 (x : Plane) : ℝ := x.1^2+x.2^2

private theorem unit_int {f : Plane → ℝ} (hc : Continuous f) :
    (∫ x, f x ∂unit) = L⁻¹ * ∫ θ in (0:ℝ)..L, f (u θ) := by
  simpa [point, u] using circle_integral (0,0) 1 hc

private theorem rotated_area (x : Plane) (θ g : ℝ) (hg : 0 ≤ Real.sin g) :
    area x (u (θ-g)) (u (θ+g)) = Real.sin g * |pr x θ - Real.cos g| := by
  unfold area u pr
  dsimp only
  rw [Real.cos_sub, Real.cos_add, Real.sin_add, Real.sin_sub]
  have H := Real.sin_sq_add_cos_sq θ
  have key :
      (Real.cos θ * Real.cos g + Real.sin θ * Real.sin g - x.1) *
      (Real.sin θ * Real.cos g + Real.cos θ * Real.sin g - x.2) -
      (Real.sin θ * Real.cos g - Real.cos θ * Real.sin g - x.2) *
      (Real.cos θ * Real.cos g - Real.sin θ * Real.sin g - x.1)
      = -(2 * Real.sin g * (x.1*Real.cos θ + x.2*Real.sin θ - Real.cos g)) := by
    linear_combination 2 * Real.sin g * Real.cos g * H
  rw [key, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sin g)]
  ring

theorem two_circle_formula (x : Plane) :
    (∫ y, ∫ z, area x y z ∂unit ∂unit) =
      L⁻¹ * (L⁻¹ * (2 * ∫ θ in (0:ℝ)..L, ∫ s in (-1:ℝ)..1, |pr x θ - s|)) := by
  let f := fun a b => area x (u a) (u b)
  have cf : Continuous f.uncurry := by unfold f Function.uncurry area u; fun_prop
  have per (θ : ℝ) : u (θ+L) = u θ := by
    simp [u, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have independent := independent_angles_integral (L := L) (by positivity) cf
    (by intro a b; simp only [f, per]) (by intro a b; simp only [f, per])
  have inner (θ : ℝ) : (∫ g in (0:ℝ)..L/2, f (θ-g) (θ+g)) =
      ∫ s in (-1:ℝ)..1, |pr x θ - s| := by
    rw [show L/2=Real.pi by unfold L; ring, ← chord_substitution]
    apply intervalIntegral.integral_congr
    intro g hg
    rw [uIcc_of_le Real.pi_pos.le] at hg
    exact rotated_area x θ g (Real.sin_nonneg_of_mem_Icc hg)
  simp_rw [inner] at independent
  have inside (y : Plane) : (∫ z, area x y z ∂unit) =
      L⁻¹ * ∫ b in (0:ℝ)..L, area x y (u b) :=
    unit_int (by unfold area; fun_prop)
  have hc : Continuous (fun y : Plane => L⁻¹ * ∫ b in (0:ℝ)..L, area x y (u b)) := by
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry area u
    fun_prop
  simp_rw [inside]
  rw [unit_int hc, intervalIntegral.integral_const_mul]
  exact congrArg (fun v : ℝ => L⁻¹ * (L⁻¹ * v)) independent

private theorem projections (x : Plane) (θ : ℝ) :
    (pr x θ)^2 + (pr x (θ+Real.pi/2))^2 = radius2 x := by
  unfold pr radius2
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linear_combination (x.1^2+x.2^2) * Real.sin_sq_add_cos_sq θ

private theorem projection_integral (x : Plane) :
    (∫ θ in (0:ℝ)..L, (pr x θ)^2) = L * radius2 x / 2 := by
  have hc : Continuous (fun t => (pr x t)^2) := by unfold pr; fun_prop
  have h := shift_period L (Real.pi/2) hc (by intro t; simp [pr, Real.cos_add_two_pi,
    Real.sin_add_two_pi])
  have add := intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) (0:ℝ) L)
    ((hc.comp (continuous_id.add (continuous_const (y := Real.pi/2)))).intervalIntegrable (μ := volume) (0:ℝ) L)
  change (∫ t in (0:ℝ)..L, (pr x t)^2 + (pr x (t+Real.pi/2))^2) = _ at add
  simp only [projections, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at add
  change _ = (∫ t in (0:ℝ)..L, (pr x t)^2) + ∫ t in (0:ℝ)..L, (pr x (t+Real.pi/2))^2 at add
  linarith

theorem two_circle_disk {x : Plane} (hx : radius2 x ≤ 1) :
    (∫ y, ∫ z, area x y z ∂unit ∂unit) = (1+radius2 x/2)/Real.pi := by
  rw [two_circle_formula]
  have h (t : ℝ) : (∫ s in (-1:ℝ)..1, |pr x t - s|) = 1+(pr x t)^2 := by
    have hp := projections x t
    have hs := sq_nonneg (pr x (t+Real.pi/2))
    apply chord_inside <;> nlinarith
  simp_rw [h]
  have hc : Continuous (fun t => (pr x t)^2) := by unfold pr; fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, projection_integral]
  unfold L
  field_simp
  ring

#print axioms two_circle_disk
end Triangle794

/- The majorant, circle moments, and all circle equality examples. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794

theorem two_circle_global (x : Plane) :
    (∫ y, ∫ z, area x y z ∂unit ∂unit) ≤ (1+radius2 x/2)/Real.pi := by
  rw [two_circle_formula]
  have hc : Continuous (fun t => (pr x t)^2) := by unfold pr; fun_prop
  have hf : Continuous (fun θ => ∫ s in (-1:ℝ)..1, |pr x θ - s|) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry pr
    fun_prop
  have om := intervalIntegral.integral_mono_on (by positivity : 0 ≤ L)
    (hf.intervalIntegrable (μ := volume) 0 L)
    ((continuous_const.add hc).intervalIntegrable (μ := volume) 0 L)
    (fun θ _ => chord_majorant (pr x θ))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, projection_integral] at om
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left om (by norm_num : 0 ≤ (2:ℝ))) (by positivity : 0 ≤ L⁻¹))
    (by positivity : 0 ≤ L⁻¹)
  apply b.trans_eq
  unfold L
  field_simp
  ring

theorem mixed_circle_majorant (P : Measure Plane) [IsProbabilityMeasure P]
    (hP : Integrable radius2 P) :
    mixed P unit unit ≤ (1 + (∫ x, radius2 x ∂P)/2)/Real.pi := by
  unfold mixed
  calc
    _ ≤ ∫ x, (1+radius2 x/2)/Real.pi ∂P := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun x => ?_))
        (((integrable_const 1).add (hP.div_const 2)).div_const Real.pi)
        (Eventually.of_forall two_circle_global)
      exact integral_nonneg (fun y => integral_nonneg (fun z => div_nonneg (abs_nonneg _) (by norm_num)))
    _ = _ := by
      rw [integral_div, integral_add (integrable_const 1) (hP.div_const 2), integral_div]
      simp

theorem circle_area_unit :
    mixed unit unit unit = 3 / (2 * Real.pi) := by
  letI := circle_probability (0,0) 1
  unfold mixed
  calc
    _ = ∫ _ : Plane, (3 / (2*Real.pi)) ∂unit := by
      apply integral_congr_ae
      filter_upwards [circle_radius_ae (0,0) 1] with x hx
      have h : radius2 x = 1 := by simpa [radius2, squaredDist] using hx
      rw [two_circle_disk h.le, h]
      ring
    _ = _ := by simp

theorem circle_dist (c x : Plane) (r : ℝ) :
    (∫ y, squaredDist x y ∂circleLaw c r) = squaredDist x c + r^2 := by
  rw [circle_integral c r (show Continuous (squaredDist x) by unfold squaredDist; fun_prop)]
  let f := fun t => squaredDist x (point c r t)
  have hc : Continuous f := by unfold f squaredDist point; fun_prop
  have per (t : ℝ) : f (t+L)=f t := by simp [f, point, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have shift := shift_period L Real.pi hc per
  have anti (t : ℝ) : f t + f (t+Real.pi) = 2*(squaredDist x c+r^2) := by
    simp only [f, squaredDist, point, Real.sin_add_pi, Real.cos_add_pi]
    linear_combination 2*r^2 * Real.sin_sq_add_cos_sq t
  have ha := intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 L)
    ((hc.comp (continuous_id.add (continuous_const (y := Real.pi)))).intervalIntegrable
      (μ := volume) 0 L)
  change (∫ t in (0:ℝ)..L, f t + f (t+Real.pi)) = _ at ha
  simp only [anti, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ha
  change _ = (∫ t in (0:ℝ)..L, f t) + ∫ t in (0:ℝ)..L, f (t+Real.pi) at ha
  have sum : (∫ t in (0:ℝ)..L, f t) = L*(squaredDist x c+r^2) := by linarith
  change L⁻¹ * (∫ t in (0:ℝ)..L, f t) = _
  rw [sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem circle_pair (c : Plane) (r : ℝ) : pairMoment (circleLaw c r) = 2*r^2 := by
  letI := circle_probability c r
  unfold pairMoment
  simp_rw [circle_dist]
  calc
    _ = ∫ _ : Plane, 2*r^2 ∂circleLaw c r := by
      apply integral_congr_ae
      filter_upwards [circle_radius_ae c r] with x hx
      rw [hx]; ring
    _ = _ := by simp

private def sim (c : Plane) (r : ℝ) (x : Plane) : Plane := (c.1+r*x.1, c.2+r*x.2)
private theorem contSim (c : Plane) (r : ℝ) : Continuous (sim c r) := by unfold sim; fun_prop

theorem circle_push (c : Plane) (r : ℝ) :
    Measure.map (sim c r) unit = circleLaw c r := by
  unfold unit circleLaw
  rw [Measure.map_map (contSim c r).measurable (contPoint (0,0) 1).measurable]
  simp [sim, Function.comp_def]

private theorem sim_area (c : Plane) (r : ℝ) (x y z : Plane) :
    area (sim c r x) (sim c r y) (sim c r z) = r^2 * area x y z := by
  unfold area sim
  dsimp only
  rw [show (c.1+r*y.1-(c.1+r*x.1))*(c.2+r*z.2-(c.2+r*x.2))-
    (c.2+r*y.2-(c.2+r*x.2))*(c.1+r*z.1-(c.1+r*x.1)) =
    r^2*((y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg r)]
  ring

theorem mixed_sim (P : Measure Plane) [IsProbabilityMeasure P] (c : Plane) (r : ℝ) :
    let Q := Measure.map (sim c r) P
    mixed Q Q Q = r^2 * mixed P P P := by
  let S := sim c r
  let Q := Measure.map S P
  have hm := (contSim c r).measurable
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map hm.aemeasurable
  have pull (f : Plane → ℝ) (hf : StronglyMeasurable f) :
      (∫ x, f x ∂Q) = ∫ x, f (S x) ∂P := integral_map hm.aemeasurable hf.aestronglyMeasurable
  have inner (x y : Plane) : (∫ z, area (S x) (S y) z ∂Q) =
      r^2 * ∫ z, area x y z ∂P := by
    rw [pull _ (show Continuous (area (S x) (S y)) by unfold area; fun_prop).stronglyMeasurable]
    simp_rw [show ∀ z, area (S x) (S y) (S z) = r^2*area x y z from sim_area c r x y,
      integral_const_mul]
  have one (x : Plane) : StronglyMeasurable (fun y => ∫ z, area x y z ∂Q) :=
    (show Continuous (area x).uncurry by unfold Function.uncurry area; fun_prop).stronglyMeasurable.integral_prod_right
  have mid (x : Plane) : (∫ y, ∫ z, area (S x) y z ∂Q ∂Q) =
      r^2 * ∫ y, ∫ z, area x y z ∂P ∂P := by
    rw [pull _ (one _)]
    simp_rw [inner, integral_const_mul]
  have both : StronglyMeasurable (fun p : Plane × Plane => ∫ z, area p.1 p.2 z ∂Q) :=
    (show Continuous (fun p : (Plane × Plane) × Plane => area p.1.1 p.1.2 p.2) by
      unfold area; fun_prop).stronglyMeasurable.integral_prod_right
  change (∫ x, ∫ y, ∫ z, area x y z ∂Q ∂Q ∂Q) = _
  rw [pull _ both.integral_prod_right]
  simp_rw [mid, integral_const_mul, mixed]

theorem circles_attain (c : Plane) (r : ℝ) :
    mixed (circleLaw c r) (circleLaw c r) (circleLaw c r) =
      (3 / (4 * Real.pi)) * pairMoment (circleLaw c r) := by
  letI := circle_probability (0,0) 1
  rw [circle_pair, ← circle_push, mixed_sim, circle_area_unit]
  ring

#print axioms mixed_circle_majorant
#print axioms circle_pair
#print axioms circle_area_unit
#print axioms circles_attain
end Triangle794

/- Recovery of a real probability measure from its absolute-distance potential. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Triangle794

private abbrev stepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def absSlope (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (|s + stepSize n - x| - |s-x|) / stepSize n
private def rightSign (s x : ℝ) : ℝ := if x ≤ s then 1 else -1

private theorem slope_lim (s x : ℝ) :
    Tendsto (fun n => absSlope s n x) atTop (𝓝 (rightSign s x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x ≤ s
  · apply Eventually.of_forall
    intro n
    have hp : 0 < stepSize n := by unfold stepSize; positivity
    simp only [absSlope, rightSign, if_pos h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (show 0 ≤ s + stepSize n - x by linarith)]
    field_simp
    ring
  · have hxs : 0 < x - s := sub_pos.mpr (lt_of_not_ge h)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hxs] with n hn
    have hh : stepSize n < x - s := hn
    have hp : 0 < stepSize n := by unfold stepSize; positivity
    simp only [rightSign, if_neg h, absSlope, abs_of_nonpos (show s-x ≤ 0 by linarith),
      abs_of_nonpos (show s+stepSize n-x ≤ 0 by linarith)]
    field_simp
    ring

private theorem integrated_slope (P : Measure ℝ) [IsProbabilityMeasure P] (s : ℝ) :
    Tendsto (fun n => ∫ x, absSlope s n x ∂P) atTop (𝓝 (2 * P.real (Iic s) - 1)) := by
  have D := tendsto_integral_of_dominated_convergence (μ := P) (F := absSlope s)
    (f := rightSign s) (fun _ => (1 : ℝ))
  have I : Integrable ((Iic s).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have E : (∫ x, rightSign s x ∂P) = 2 * P.real (Iic s) - 1 := by
    have E' : rightSign s = fun x => 2 * (Iic s).indicator (1 : ℝ → ℝ) x - 1 := by
      funext x
      by_cases h : x ≤ s <;> norm_num [rightSign, Set.indicator, h]
    rw [E', integral_sub (I.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_indicator_one measurableSet_Iic]
    simp
  rw [← E]
  apply D
  · intro n
    exact (show Continuous (absSlope s n) by unfold absSlope; fun_prop).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    apply Eventually.of_forall
    intro x
    have hp : 0 < stepSize n := by unfold stepSize; positivity
    rw [absSlope, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ |(s + stepSize n - x) - (s-x)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = _ := by rw [show s+stepSize n-x-(s-x)=stepSize n by ring, abs_of_pos hp, one_mul]
  · exact Eventually.of_forall (slope_lim s)

theorem eq_of_abs_potentials (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : ℝ => x) P) (hQ : Integrable (fun x : ℝ => x) Q)
    (h : ∀ s : ℝ, (∫ x, |s-x| ∂P) = ∫ x, |s-x| ∂Q) : P = Q := by
  apply Measure.ext_of_Iic
  intro s
  have I (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
      (∫ x, absSlope s n x ∂μ) =
        ((∫ x, |s+stepSize n-x| ∂μ) - ∫ x, |s-x| ∂μ) / stepSize n := by
    unfold absSlope
    have ia (a : ℝ) : Integrable (fun x : ℝ => |a-x|) μ := ((integrable_const a).sub hi).abs
    rw [integral_div, integral_sub (ia _) (ia _)]
  have e : (fun n => ∫ x, absSlope s n x ∂P) = (fun n => ∫ x, absSlope s n x ∂Q) := by
    funext n
    rw [I P hP n, I Q hQ n, h, h]
  have lim := integrated_slope P s
  rw [e] at lim
  have eqv := tendsto_nhds_unique lim (integrated_slope Q s)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real (Iic s) = Q.real (Iic s)
  linarith
#print axioms eq_of_abs_potentials
end Triangle794

/- Centering, variance, and the reduction of the exact registered theorem. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794

private def poly (b t a d : ℝ) (x : Plane) :=
  b + t*radius2 x + a*x.1 + d*x.2

private theorem poly_integral (P : Measure Plane) [IsProbabilityMeasure P] (hP : Integrable radius2 P)
    (b t a d : ℝ) : Integrable (poly b t a d) P ∧
    (∫ x, poly b t a d x ∂P) = b + t*(∫ x, radius2 x ∂P) +
      a*(∫ x : Plane, x.1 ∂P) + d*(∫ x : Plane, x.2 ∂P) := by
  have bound : Integrable (fun x => 1 + radius2 x) P := (integrable_const 1).add hP
  have h₁ : Integrable (fun x : Plane => x.1) P := by
    apply bound.mono' continuous_fst.aestronglyMeasurable
    apply Eventually.of_forall; intro x
    rw [Real.norm_eq_abs, abs_le]
    unfold radius2
    constructor <;> nlinarith [sq_nonneg (x.1 - 1/2), sq_nonneg (x.1 + 1/2), sq_nonneg x.2]
  have h₂ : Integrable (fun x : Plane => x.2) P := by
    apply bound.mono' continuous_snd.aestronglyMeasurable
    apply Eventually.of_forall; intro x
    rw [Real.norm_eq_abs, abs_le]
    unfold radius2
    constructor <;> nlinarith [sq_nonneg (x.2 - 1/2), sq_nonneg (x.2 + 1/2), sq_nonneg x.1]
  have c : Integrable (fun x => b+t*radius2 x) P := (integrable_const (μ := P) b).add (hP.const_mul t)
  have c' : Integrable (fun x => b+t*radius2 x+a*x.1) P := c.add (h₁.const_mul a)
  exact ⟨c'.add (h₂.const_mul d), by
    unfold poly
    rw [integral_add c' (h₂.const_mul d), integral_add c (h₁.const_mul a),
      integral_add (integrable_const b) (hP.const_mul t)]
    simp [integral_const_mul]⟩

theorem pair_variance (P : Measure Plane) [IsProbabilityMeasure P] (hP : Integrable radius2 P) :
    pairMoment P = 2*((∫ x, radius2 x ∂P) -
      ((∫ x : Plane, x.1 ∂P)^2+(∫ x : Plane, x.2 ∂P)^2)) := by
  let A := ∫ x, radius2 x ∂P
  let m := ∫ x : Plane, x.1 ∂P
  let n := ∫ x : Plane, x.2 ∂P
  have one (x : Plane) : (∫ y, squaredDist x y ∂P) = poly A 1 (-2*m) (-2*n) x := by
    have ef : squaredDist x = poly (radius2 x) 1 (-2*x.1) (-2*x.2) := by
      funext y; unfold poly radius2 squaredDist; ring
    rw [ef, (poly_integral P hP _ _ _ _).2]
    unfold poly A m n
    ring
  unfold pairMoment
  simp_rw [one]
  rw [(poly_integral P hP _ _ _ _).2]
  dsimp [A,m,n]
  ring

def CircleCubic : Prop := ∀ (Q : Measure Plane), IsProbabilityMeasure Q →
  Integrable radius2 Q → (∫ x, radius2 x ∂Q) = 1 →
    (mixed unit unit unit)^2 * mixed Q Q Q ≤ (mixed Q unit unit)^3

theorem registered_of_circleCubic (geom : CircleCubic) : Registered := by
  intro P hProb hp hPair
  letI := hProb
  let m := ∫ x : Plane, x.1 ∂P
  let n := ∫ x : Plane, x.2 ∂P
  let A := ∫ x, radius2 x ∂P
  let r := Real.sqrt (A-(m^2+n^2))
  have hv : pairMoment P = 2*(A-(m^2+n^2)) := pair_variance P hp
  have hvpos : 0 < A-(m^2+n^2) := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 hvpos
  have hrsq : r^2 = A-(m^2+n^2) := Real.sq_sqrt hvpos.le
  let S := sim (-m/r,-n/r) (1/r)
  let Q := Measure.map S P
  have hs : Measurable S := (contSim _ _).measurable
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map hs.aemeasurable
  have quad : (fun x => radius2 (S x)) =
      poly ((m^2+n^2)/r^2) (1/r^2) (-2*m/r^2) (-2*n/r^2) := by
    funext x; dsimp [S, sim, radius2, poly]; ring
  have data := poly_integral P hp ((m^2+n^2)/r^2) (1/r^2) (-2*m/r^2) (-2*n/r^2)
  have mc : Continuous radius2 := by unfold radius2; fun_prop
  have iq : Integrable radius2 Q := by
    apply (integrable_map_measure mc.aestronglyMeasurable hs.aemeasurable).2
    change Integrable (fun x => radius2 (S x)) P
    rw [quad]; exact data.1
  have mq : (∫ x, radius2 x ∂Q) = 1 := by
    rw [show Q = Measure.map S P from rfl, integral_map hs.aemeasurable mc.aestronglyMeasurable,
      quad, data.2]
    change (m^2+n^2)/r^2 + (1/r^2)*A+(-2*m/r^2)*m+(-2*n/r^2)*n=1
    field_simp [hr.ne']
    linarith
  have upper := mixed_circle_majorant Q iq
  rw [mq] at upper
  have H := geom Q inferInstance iq mq
  rw [circle_area_unit] at H
  have H' : mixed Q Q Q ≤ 3/(2*Real.pi) := by
    apply mixed_conclusion (by positivity) (M := mixed Q unit unit) _ _ H
    · unfold mixed
      exact integral_nonneg (fun x => integral_nonneg (fun y => integral_nonneg
        (fun z => div_nonneg (abs_nonneg _) (by norm_num))))
    · exact upper.trans_eq (by ring)
  have sc : mixed Q Q Q = (1/r)^2 * mixed P P P := mixed_sim P _ _
  have hp' : mixed P P P = r^2 * mixed Q Q Q := by
    rw [sc]; field_simp [hr.ne']
  rw [hp', hv, ← hrsq]
  calc
    _ ≤ r^2 * (3/(2*Real.pi)) := mul_le_mul_of_nonneg_left H' (sq_nonneg r)
    _ = _ := by ring

#print axioms registered_of_circleCubic
end Triangle794

/- Lift support, projected measures, and circle admissibility. -/
open MeasureTheory Set Filter
noncomputable section
namespace Triangle794

theorem projected_laws_of_lift (P Q : Measure Plane)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : Integrable radius2 P) (hq : Integrable radius2 Q)
    (lift : ∀ t a b : ℝ,
      (∫ x : Plane, |t + a*x.1+b*x.2| ∂P) = ∫ x : Plane, |t+a*x.1+b*x.2| ∂Q)
    (a b : ℝ) :
    Measure.map (fun x : Plane => a*x.1+b*x.2) P =
      Measure.map (fun x : Plane => a*x.1+b*x.2) Q := by
  let f := fun x : Plane => a*x.1+b*x.2
  have hf : Continuous f := by unfold f; fun_prop
  letI : IsProbabilityMeasure (Measure.map f P) := isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Measure.map f Q) := isProbabilityMeasure_map hf.aemeasurable
  have I (M : Measure Plane) [IsProbabilityMeasure M] (hm : Integrable radius2 M) :
      Integrable (fun x : ℝ => x) (Measure.map f M) := by
    apply (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2
    change Integrable f M
    have e : f = poly 0 0 a b := by funext x; simp [f, poly]
    rw [e]
    exact (poly_integral M hm 0 0 a b).1
  refine eq_of_abs_potentials (Measure.map f P) (Measure.map f Q) (I P hp) (I Q hq) ?_
  intro s
  have hc : Continuous (fun x : ℝ => |s-x|) := (continuous_const.sub continuous_id).abs
  rw [integral_map hf.aemeasurable hc.aestronglyMeasurable, integral_map hf.aemeasurable hc.aestronglyMeasurable]
  have e (x : Plane) : |s-f x| = |s+(-a)*x.1+(-b)*x.2| := by
    congr 1; dsimp [f]; ring
  simp_rw [e]
  exact lift s (-a) (-b)

theorem circle_admissible (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (circleLaw c r) ∧ Integrable radius2 (circleLaw c r) ∧
      0 < pairMoment (circleLaw c r) := by
  refine ⟨circle_probability c r, ?_, by rw [circle_pair]; positivity⟩
  have h : Continuous radius2 := by unfold radius2; fun_prop
  change Integrable radius2 (Measure.map (point c r) ang)
  apply (integrable_map_measure h.aestronglyMeasurable (contPoint c r).aemeasurable).2
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact ((h.comp (contPoint c r)).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self

#print axioms projected_laws_of_lift
#print axioms circle_admissible
#print axioms lift_det
end Triangle794
