import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace CubeShadow

variable {R : Type*} [CommRing R]

private theorem offDiagRow {n : ℕ} (i : Fin n) (b : R) :
    (∑ j : Fin n, if i = j then (0 : R) else b) = (n : R)*b-b := by
  calc
    _ = ∑ j : Fin n, (b - if i = j then b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem orderedPairs (n : ℕ) (b : R) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : R) else b) =
      (n : R)*((n : R)-1)*b := by
  simp [offDiagRow]
  ring

def weight {m : ℕ} (d a b : R) (i j : Option (Option (Fin m))) : R :=
  if i = j then 0 else
    match i, j with
    | some (some _), some (some _) => b
    | some (some _), _ => a
    | _, some (some _) => a
    | _, _ => d

theorem fixedEdgeSum (m : ℕ) (d a b : R) :
    (∑ i, ∑ j, weight (m := m) d a b i j) =
      2*d + 4*(m : R)*a + (m : R)*((m : R)-1)*b := by
  simp [Fintype.sum_option, weight, offDiagRow, Finset.sum_add_distrib]
  ring

end CubeShadow

open MeasureTheory
open scoped BigOperators
noncomputable section

namespace CubeAudit

abbrev iid (μ : Measure ℝ) (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => μ)

theorem select {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (e : I ↪ J) :
    MeasurePreserving (fun (x : J → ℝ) i => x (e i)) (iid μ J) (iid μ I) := by
  classical
  let b : I ≃ Set.range e := Equiv.ofInjective e e.injective
  have hs := measurePreserving_piEquivPiSubtypeProd
    (fun _ : J => μ) (fun j => j ∈ Set.range e)
  have hf : MeasurePreserving Prod.fst
      ((iid μ (Set.range e)).prod (iid μ {j : J // j ∉ Set.range e}))
      (iid μ (Set.range e)) := ⟨measurable_fst, by simp⟩
  have hsame : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) (fun j => j ∈ Set.range e))
      (iid μ J) ((iid μ (Set.range e)).prod (iid μ {j : J // j ∉ Set.range e})) := by
    convert hs using 1
    congr 2
    apply Subsingleton.elim
  have hp : MeasurePreserving (fun (x : J → ℝ) (j : Set.range e) => x j)
      (iid μ J) (iid μ (Set.range e)) := hf.comp (f := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) (fun j => j ∈ Set.range e)) hsame
  have hr := measurePreserving_arrowCongr' (fun _ : Set.range e => μ)
    (fun _ : I => μ) b.symm (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  exact hr.comp (f := fun (x : J → ℝ) (j : Set.range e) => x j) hp

theorem expectation_pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B}
    (h : MeasurePreserving f μ ν) (g : B → ℝ) (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

def rad (x y : ℝ) : ℝ := Real.sqrt (x^2 + y^2)

theorem rad_comm (x y : ℝ) : rad x y = rad y x := by simp [rad, add_comm]

theorem rad_sq (x y : ℝ) : rad x y ^ 2 = x^2 + y^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))

def overlap (μ : Measure ℝ) := ∫ x : Fin 3 → ℝ,
  rad (x 0) (x 1) * rad (x 0) (x 2) ∂iid μ (Fin 3)

def meanRad (μ : Measure ℝ) := ∫ x : Fin 2 → ℝ,
  rad (x 0) (x 1) ∂iid μ (Fin 2)

variable {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]

private theorem coordinate (i : I) :
    MeasurePreserving (fun x : I → ℝ => x i) (iid μ I) μ := by
  let e : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  exact (measurePreserving_funUnique μ Unit).comp (f := fun (x : I → ℝ) j => x (e j)) (select μ e)

private theorem shared (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∫ x : I → ℝ, rad (x i) (x j) * rad (x i) (x k) ∂iid μ I) = overlap μ := by
  let e : Fin 3 ↪ I := ⟨![i,j,k], by
    intro s t h
    fin_cases s <;> fin_cases t <;> simp_all⟩
  exact expectation_pull (select μ e) (fun x => rad (x 0) (x 1) * rad (x 0) (x 2))
    (by unfold rad; fun_prop)

private theorem disjointEdges (i j k l : I) (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∫ x : I → ℝ, rad (x i) (x j) * rad (x k) (x l) ∂iid μ I) = meanRad μ ^ 2 := by
  let e : (Fin 2 ⊕ Fin 2) ↪ I := ⟨Sum.elim ![i,j] ![k,l], by
    intro s t h
    rcases s with s|s <;> rcases t with t|t <;> fin_cases s <;> fin_cases t <;> simp_all⟩
  let H := Fin 2 → ℝ
  let g : H → ℝ := fun x => rad (x 0) (x 1)
  have hm := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ)
  have hmap := hm.comp (f := fun (x : I → ℝ) a => x (e a)) (select μ e)
  calc
    _ = ∫ p : H × H, g p.1 * g p.2 ∂(iid μ (Fin 2)).prod (iid μ (Fin 2)) :=
      expectation_pull hmap (fun p => g p.1 * g p.2) (by dsimp [g, rad, H]; fun_prop)
    _ = _ := by rw [integral_prod_mul, pow_two]; rfl

private theorem coordInt (h : Integrable (fun t : ℝ => t^2) μ) (i : I) :
    Integrable (fun x : I → ℝ => (x i)^2) (iid μ I) :=
  ((coordinate μ i).integrable_comp h.aestronglyMeasurable).2 h

def second (μ : Measure ℝ) := ∫ t : ℝ, t^2 ∂μ

private theorem identical (h : Integrable (fun t : ℝ => t^2) μ) (i j : I) :
    (∫ x : I → ℝ, rad (x i) (x j) * rad (x i) (x j) ∂iid μ I) = 2 * second μ := by
  simp_rw [← sq, rad_sq]
  rw [integral_add (coordInt μ h i) (coordInt μ h j),
    expectation_pull (coordinate μ i) (fun t => t^2) (by fun_prop),
    expectation_pull (coordinate μ j) (fun t => t^2) (by fun_prop)]
  unfold second
  ring

private theorem productInt (h : Integrable (fun t : ℝ => t^2) μ) (i j k l : I) :
    Integrable (fun x : I → ℝ => rad (x i) (x j) * rad (x k) (x l)) (iid μ I) := by
  apply ((coordInt μ h i).add ((coordInt μ h j).add ((coordInt μ h k).add (coordInt μ h l)))).mono'
  · unfold rad
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards with x
    have hn (a b : ℝ) : 0 ≤ rad a b := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
    dsimp
    nlinarith [sq_nonneg (rad (x i) (x j) - rad (x k) (x l)), rad_sq (x i) (x j),
      rad_sq (x k) (x l), sq_nonneg (x i), sq_nonneg (x j), sq_nonneg (x k), sq_nonneg (x l)]

variable [DecidableEq I]

def edge (x : I → ℝ) (i j : I) := if i = j then 0 else rad (x i) (x j)

def shadow (x : I → ℝ) := ∑ i, ∑ j, edge x i j

private theorem edgeInt (h : Integrable (fun t : ℝ => t^2) μ) (i j k l : I) :
    Integrable (fun x : I → ℝ => edge x i j * edge x k l) (iid μ I) := by
  by_cases p : i = j <;> by_cases q : k = l <;> simp [edge, p,q, productInt μ h]

private def mixed (i j k l : I) :=
  ∫ x : I → ℝ, edge x i j * edge x k l ∂iid μ I

private theorem expand (h : Integrable (fun t : ℝ => t^2) μ) :
    (∫ x : I → ℝ, shadow x ^ 2 ∂iid μ I) = ∑ i : I, ∑ j, ∑ k, ∑ l, mixed μ i j k l := by
  simp only [shadow, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, mixed]
  have hs {f : I → (I → ℝ) → ℝ} (hi : ∀ i, Integrable (f i) (iid μ I)) :
      Integrable (fun x => ∑ i, f i x) (iid μ I) :=
    integrable_finset_sum _ fun i _ => hi i
  have rule {f : I → (I → ℝ) → ℝ} (hi : ∀ i, Integrable (f i) (iid μ I)) :
      (∫ x, ∑ i, f i x ∂iid μ I) = ∑ i, ∫ x, f i x ∂iid μ I :=
    integral_finset_sum _ fun i _ => hi i
  rw [rule (fun i => hs (fun j => hs (fun k => hs (fun l => edgeInt μ h i j k l))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [rule (fun j => hs (fun k => hs (fun l => edgeInt μ h i j k l)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [rule (fun k => hs (fun l => edgeInt μ h i j k l))]
  apply Finset.sum_congr rfl
  intro k _
  exact rule (fun l => edgeInt μ h i j k l)

private theorem sum_one (i : I) (f : I → ℝ) (a b : ℝ) (hi : f i = a)
    (hr : ∀ t, t ≠ i → f t = b) :
    ∑ t, f t = a + (Fintype.card I - 1 : ℝ)*b := by
  calc
    _ = ∑ t, (b + if t = i then a-b else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases p : t = i
      · subst t; simp [hi]
      · simp [p, hr t p]
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private theorem sum_two (i j : I) (hij : i ≠ j) (f : I → ℝ) (a b c : ℝ)
    (hi : f i = a) (hj : f j = b) (hr : ∀ t, t ≠ i → t ≠ j → f t = c) :
    ∑ t, f t = a + b + (Fintype.card I - 2 : ℝ)*c := by
  calc
    _ = ∑ t, ((c + if t = i then a-c else 0) + if t = j then b-c else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases p : t = i
      · subst t; simp [hi,hij]
      by_cases q : t = j
      · subst t; simp [hj,hij.symm]
      · simp [p,q,hr t p q]
    _ = _ := by simp [Finset.sum_add_distrib]; ring

omit [Fintype I] in
private theorem edgeSwap (x : I → ℝ) (i j : I) : edge x i j = edge x j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp [edge,h,Ne.symm h,rad_comm (x i) (x j)]

omit [IsProbabilityMeasure μ] in
private theorem leftSwap (i j k l : I) : mixed μ i j k l = mixed μ j i k l := by
  unfold mixed
  simp_rw [edgeSwap _ i j]

omit [IsProbabilityMeasure μ] in
private theorem rightSwap (i j k l : I) : mixed μ i j k l = mixed μ i j l k := by
  unfold mixed
  simp_rw [edgeSwap _ k l]

omit [IsProbabilityMeasure μ] in
@[simp] private theorem mixed_diag (i j k : I) : mixed μ i j k k = 0 := by simp [mixed,edge]

private theorem commonEdge (i j k : I) (p : i ≠ j) (q : i ≠ k) (r : j ≠ k) :
    mixed μ i j i k = overlap μ := by simpa [mixed,edge,p,q] using shared μ i j k p q r

private theorem endRow (h : Integrable (fun x : ℝ => x^2) μ) (i j : I) (p : i ≠ j) :
    ∑ l : I, mixed μ i j i l = 2*second μ + (Fintype.card I - 2 : ℝ)*overlap μ := by
  rw [sum_two i j p _ 0 (2*second μ) (overlap μ) (mixed_diag μ _ _ _)
    (by simpa [mixed,edge,p] using identical μ h i j)
    (fun t ti tj => commonEdge μ i j t p ti.symm tj.symm), zero_add]

private theorem outerRow (i j k : I) (p : i ≠ j) (q : k ≠ i) (r : k ≠ j) :
    ∑ l : I, mixed μ i j k l = 2*overlap μ + (Fintype.card I - 3 : ℝ)*meanRad μ ^ 2 := by
  let b := meanRad μ ^ 2
  have H := sum_two i j p (fun l => mixed μ i j k l + if l=k then b else 0)
    (overlap μ) (overlap μ) b
    (by simp [q.symm, rightSwap μ i j k i, commonEdge μ i j k p q.symm r.symm])
    (by simp [r.symm, leftSwap μ i j k j, rightSwap μ j i k j,
      commonEdge μ j i k p.symm r.symm q.symm])
    (by
      intro l li lj
      by_cases lk : l = k
      · subst l; simp
      · simp [lk, mixed, edge, p, (Ne.symm lk),
          disjointEdges μ i j k l p q.symm li.symm r.symm lj.symm (Ne.symm lk), b])
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
  dsimp [b] at H
  linarith

private theorem fullRow (h : Integrable (fun x : ℝ => x^2) μ) (i j : I) (p : i ≠ j) :
    ∑ k : I, ∑ l, mixed μ i j k l =
      4*second μ + 4*(Fintype.card I - 2 : ℝ)*overlap μ +
        (Fintype.card I - 2 : ℝ)*(Fintype.card I - 3 : ℝ)*meanRad μ ^ 2 := by
  rw [sum_two i j p _ _ _ _ (endRow μ h i j p)
    (by simp_rw [leftSwap μ i j j]; exact endRow μ h j i p.symm)
    (fun k ki kj => outerRow μ i j k p ki kj)]
  ring

theorem product_second (h : Integrable (fun x : ℝ => x^2) μ) :
    (∫ x : I → ℝ, shadow x ^ 2 ∂iid μ I) =
      (Fintype.card I : ℝ)*(Fintype.card I - 1 : ℝ)*
       (4*second μ + 4*(Fintype.card I - 2 : ℝ)*overlap μ +
        (Fintype.card I - 2 : ℝ)*(Fintype.card I - 3 : ℝ)*meanRad μ ^ 2) := by
  rw [expand μ h]
  let c := 4*second μ + 4*(Fintype.card I - 2 : ℝ)*overlap μ +
    (Fintype.card I - 2 : ℝ)*(Fintype.card I - 3 : ℝ)*meanRad μ ^ 2
  have hi (i : I) : ∑ j : I, ∑ k, ∑ l, mixed μ i j k l = (Fintype.card I - 1 : ℝ)*c := by
    rw [sum_one i _ 0 c (by simp [mixed,edge]) (fun j hj => fullRow μ h i j hj.symm), zero_add]
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [c]
  ring

omit [IsProbabilityMeasure μ] in
private theorem shadow_measurable : Measurable (shadow : (I → ℝ) → ℝ) := by
  unfold shadow
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  by_cases h : i = j <;> simp only [edge, h, if_true, if_false, rad] <;> fun_prop

theorem shadow_scale (r : ℝ) (u : I → ℝ) :
    shadow (fun i => r * u i) = |r| * shadow u := by
  have scale (a b : ℝ) : rad (r*a) (r*b) = |r| * rad a b := by
    unfold rad
    rw [show (r*a)^2 + (r*b)^2 = r^2*(a^2+b^2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  unfold shadow
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [edge,h,scale]

theorem angular_second (h : Integrable (fun x : ℝ => x^2) μ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (σ : Measure (I → ℝ))
    [IsProbabilityMeasure σ]
    (polar : MeasurePreserving (fun p : ℝ × (I → ℝ) => fun i => p.1 * p.2 i)
      (ρ.prod σ) (iid μ I))
    (hR : second ρ = (Fintype.card I : ℝ)) (hn : 0 < Fintype.card I) :
    (∫ u, shadow u ^ 2 ∂σ) = (Fintype.card I - 1 : ℝ)*
       (4*second μ + 4*(Fintype.card I - 2 : ℝ)*overlap μ +
        (Fintype.card I - 2 : ℝ)*(Fintype.card I - 3 : ℝ)*meanRad μ ^ 2) := by
  have hp := expectation_pull polar (fun x => shadow x^2) (shadow_measurable.pow_const 2)
  have hp' : (∫ p : ℝ × (I → ℝ), p.1^2 * shadow p.2^2 ∂ρ.prod σ) =
      ∫ x : I → ℝ, shadow x^2 ∂iid μ I := by
    simpa only [shadow_scale, mul_pow, sq_abs] using hp
  rw [integral_prod_mul (fun r : ℝ => r^2) (fun u => shadow u^2)] at hp'
  change second ρ * _ = _ at hp'
  rw [hR, product_second μ h, mul_assoc] at hp'
  exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn : (Fintype.card I : ℝ) ≠ 0) hp'

def radius (x : I → ℝ) := Real.sqrt (∑ i, x i^2)
def direction (x : I → ℝ) (i : I) := x i / radius x

omit [DecidableEq I] in
private theorem radius_sq (x : I → ℝ) : radius x ^ 2 = ∑ i, x i^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

omit [DecidableEq I] in
private theorem recover (x : I → ℝ) : (fun i => radius x * direction x i) = x := by
  funext i
  by_cases h : radius x = 0
  · have hs := radius_sq x
    rw [h, zero_pow (by decide), eq_comm] at hs
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j))).1 hs i (Finset.mem_univ i)
    simp [h, sq_eq_zero_iff.mp h0]
  · unfold direction
    field_simp

theorem normalized_second (h : Integrable (fun t : ℝ => t^2) μ)
    (h₂ : second μ = 1) (hn : 0 < Fintype.card I)
    (indep : (iid μ I).map (fun x => (radius x, direction x)) =
      ((iid μ I).map radius).prod ((iid μ I).map direction)) :
    (∫ x : I → ℝ, shadow (direction x)^2 ∂iid μ I) =
      (Fintype.card I - 1 : ℝ)*(4 + 4*(Fintype.card I - 2 : ℝ)*overlap μ +
        (Fintype.card I - 2 : ℝ)*(Fintype.card I - 3 : ℝ)*meanRad μ^2) := by
  let P := iid μ I
  have mr : Measurable (radius : (I → ℝ) → ℝ) := by unfold radius; fun_prop
  have mu : Measurable (direction : (I → ℝ) → (I → ℝ)) := by unfold direction; fun_prop
  let R := P.map radius
  let U := P.map direction
  letI : IsProbabilityMeasure R := isProbabilityMeasure_map mr.aemeasurable
  letI : IsProbabilityMeasure U := isProbabilityMeasure_map mu.aemeasurable
  have mh : Measurable (fun p : ℝ × (I → ℝ) => fun i => p.1 * p.2 i) := by fun_prop
  have mp : MeasurePreserving (fun p : ℝ × (I → ℝ) => fun i => p.1 * p.2 i) (R.prod U) P := by
    refine ⟨mh, ?_⟩
    change Measure.map _ (((iid μ I).map radius).prod ((iid μ I).map direction)) = _
    rw [← indep, Measure.map_map mh (mr.prodMk mu)]
    change Measure.map (fun x : I → ℝ => fun i => radius x * direction x i) (iid μ I) = iid μ I
    rw [show (fun x : I → ℝ => fun i => radius x * direction x i) = id from funext recover,
      Measure.map_id]
  have hR : second R = (Fintype.card I : ℝ) := by
    unfold second
    change (∫ r : ℝ, r^2 ∂P.map radius) = _
    rw [integral_map (μ := P) (f := fun r : ℝ => r^2) mr.aemeasurable (by fun_prop)]
    simp_rw [radius_sq]
    rw [integral_finset_sum _ (fun i _ => coordInt μ h i)]
    have hi (i : I) : (∫ x : I → ℝ, x i ^ 2 ∂iid μ I) = 1 :=
      (expectation_pull (coordinate μ i) (fun t => t^2) (by fun_prop)).trans h₂
    simp [hi]
  have H := angular_second μ h R U mp hR hn
  rw [h₂, mul_one] at H
  exact (integral_map mu.aemeasurable (shadow_measurable.pow_const 2).aestronglyMeasurable).symm.trans H

def directionZeta (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ((∫ x : Fin n → ℝ, shadow (direction x)^2 ∂iid μ (Fin n)) -
    4*(n - 1 : ℝ) - (Real.pi / 2)*(n - 1 : ℝ)*(n - 2 : ℝ)*(n - 3 : ℝ)) /
    ((n - 1 : ℝ)*(n - 2 : ℝ))

theorem finch_coefficient (n : ℕ) (hn : 3 ≤ n)
    (h : Integrable (fun t : ℝ => t^2) μ) (h₂ : second μ = 1)
    (hRay : meanRad μ^2 = Real.pi/2)
    (indep : (iid μ (Fin n)).map (fun x => (radius x, direction x)) =
      ((iid μ (Fin n)).map radius).prod ((iid μ (Fin n)).map direction)) :
    directionZeta μ n = 4*overlap μ := by
  have hpos : 0 < Fintype.card (Fin n) := by simp; omega
  have H := normalized_second μ h h₂ hpos indep
  simp only [Fintype.card_fin, hRay] at H
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : ((n : ℝ)-1)*((n : ℝ)-2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  unfold directionZeta
  rw [H, div_eq_iff hden]
  ring

def radialFactors (μ : Measure ℝ) (n : ℕ) :=
  (iid μ (Fin n)).map (fun x => (radius x, direction x)) =
    ((iid μ (Fin n)).map radius).prod ((iid μ (Fin n)).map direction)

theorem coefficient_independent (n : ℕ) (hn : 3 ≤ n)
    (h₂ : second μ = 1) (hRay : meanRad μ^2 = Real.pi/2)
    (hnPolar : radialFactors μ n) (h₃Polar : radialFactors μ 3) :
    directionZeta μ n = directionZeta μ 3 := by
  have h : Integrable (fun t : ℝ => t^2) μ := by
    by_contra bad
    unfold second at h₂
    rw [integral_undef bad] at h₂
    norm_num at h₂
  exact (finch_coefficient μ n hn h h₂ hRay hnPolar).trans
    (finch_coefficient μ 3 (by decide) h h₂ hRay h₃Polar).symm
open Real ProbabilityTheory Set

abbrev gaussian := gaussianReal 0 1

private theorem gamma32 :
    (1/2 : ℝ) ^ (-((2:ℝ)+1)/2) * Real.Gamma (((2:ℝ)+1)/2) = Real.sqrt (2*Real.pi) := by
  have he : (-((2:ℝ)+1)/2) = -(1+1/2 : ℝ) := by norm_num
  have hg : (((2:ℝ)+1)/2) = 1/2+1 := by norm_num
  rw [he, hg, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    one_div (2:ℝ), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    inv_inv, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
    ← one_div (2:ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem std_pdf (x : ℝ) : gaussianPDFReal 0 1 x =
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ)*x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

theorem gaussian_second : second gaussian = 1 := by
  let f := fun x : ℝ => x^2 * Real.exp (-(1/2 : ℝ)*x^2)
  have halfMoment : (∫ x in Set.Ioi (0:ℝ), f x) = Real.sqrt (2*Real.pi)/2 := by
    have H := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=2) (b:=1/2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Real.rpow_two] at H
    rw [show (∫ x in Set.Ioi (0:ℝ), f x) = _ from H, ← gamma32]
    ring
  have evenMoment : (∫ x : ℝ, f x) = 2 * ∫ x in Set.Ioi (0:ℝ), f x := by
    simpa [f, sq_abs] using (@integral_comp_abs f)
  unfold second
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  calc
    _ = (Real.sqrt (2*Real.pi))⁻¹ * ∫ x : ℝ, f x := by
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [std_pdf, smul_eq_mul]
      dsimp [f]
      ring
    _ = 1 := by rw [evenMoment,halfMoment]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2*Real.pi)]
theorem gaussian_rayleigh : meanRad gaussian = Real.sqrt (2*Real.pi)/2 := by
  let g : ℝ × ℝ → ℝ := fun z => rad z.1 z.2
  let d := gaussianPDF 0 1
  have hm : Measurable d := measurable_gaussianPDF _ _
  have hG := (measurePreserving_finTwoArrow gaussian).integral_comp' g
  change (∫ x : Fin 2 → ℝ, g (MeasurableEquiv.finTwoArrow x) ∂iid gaussian (Fin 2)) = _
  rw [hG]
  have hμ : gaussian.prod gaussian =
      (volume : Measure (ℝ × ℝ)).withDensity (fun z => d z.1 * d z.2) := by
    unfold gaussian
    rw [MeasureTheory.Measure.volume_eq_prod, gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0)]
    exact prod_withDensity hm hm
  have hD : Measurable (fun z : ℝ × ℝ => d z.1 * d z.2) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hD
    (ae_of_all _ fun z => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top) g]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp']
  have hc : (Real.sqrt (2*Real.pi)) ^ 2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  calc
    _ = (2*Real.pi)⁻¹ * ∫ z : ℂ, ‖z‖ * Real.exp (-(1/2:ℝ)*‖z‖^2) := by
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [Complex.measurableEquivRealProd_apply, ENNReal.toReal_mul, d, toReal_gaussianPDF,
        std_pdf, smul_eq_mul, g]
      have hz : rad z.re z.im = ‖z‖ := by simp [rad, Complex.norm_def, Complex.normSq_apply, pow_two]
      rw [hz]
      have hc' : ((Real.sqrt (2*Real.pi))⁻¹)^2 = (2*Real.pi)⁻¹ := by rw [inv_pow, hc]
      rw [← hc', Complex.sq_norm, Complex.normSq_apply]
      rw [show -(1/2:ℝ)*(z.re*z.re+z.im*z.im) =
          -(1/2:ℝ)*z.re^2 + -(1/2:ℝ)*z.im^2 by ring, Real.exp_add]
      ring
    _ = _ := by
      have H := Complex.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=1) (b:=1/2)
        (by norm_num) (by norm_num) (by norm_num)
      simp only [Real.rpow_one, Real.rpow_two] at H
      rw [H, ← gamma32]
      have hpi := Real.pi_pos
      field_simp
      ring

theorem gaussian_rayleigh_sq : meanRad gaussian ^ 2 = Real.pi/2 := by
  rw [gaussian_rayleigh, div_pow, Real.sq_sqrt (by positivity)]
  ring
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators

private def jointPdf {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

private theorem iid_density (I : Type*) [Fintype I] : iid gaussian I =
    volume.withDensity (fun x : I → ℝ => ENNReal.ofReal (jointPdf x)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  let R := Set.univ.pi s
  have hR : MeasurableSet R := MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  have hint : Integrable (jointPdf (I:=I)) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  have hp (x : I → ℝ) : 0 ≤ jointPdf x := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ hR, ← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hp)]
  have hprod : (∫ x in R, jointPdf x) = ∏ i, ∫ t in s i, gaussianPDFReal 0 1 t := by
    rw [← integral_indicator hR]
    calc
      _ = ∫ x : I → ℝ, ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
        congr 1
        funext x
        by_cases hx : x ∈ R
        · rw [Set.indicator_of_mem hx]
          exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm)
        · rw [Set.indicator_of_not_mem hx]
          have ex : ∃ i, x i ∉ s i := by simpa [R, Set.mem_pi] using hx
          obtain ⟨i,hi⟩ := ex
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)).symm
      _ = _ := by
        rw [integral_fintype_prod_eq_prod I (fun i => (s i).indicator (gaussianPDFReal 0 1))]
        simp only [integral_indicator (hs _)]
  rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  exact Finset.prod_congr rfl (fun _ _ => (gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal) ≠ 0) _).symm)
open Metric

private theorem separateRadial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (m : Measure E) [m.IsAddHaarMeasure]
    (g w : ℝ → ℝ) (F : E → ℝ)
    (hF : ∀ (r : ℝ) (x : E), 0 < r → F (r • x) = w r * F x) :
    (∫ x : E, g ‖x‖ * F x ∂m) =
    (∫ u : sphere (0:E) 1, F u.1 ∂m.toSphere) *
    ∫ r : Set.Ioi (0:ℝ), g r.1 * w r.1 ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  let P := sphere (0:E) 1 × Set.Ioi (0:ℝ)
  let h : P → ℝ := fun p => F p.1.1 * (g p.2.1 * w p.2.1)
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), g ‖x.1‖ * F x.1 ∂m.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E => g ‖x‖ * F x), restrict_compl_singleton]
    _ = ∫ p : P, h p ∂m.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      rw [← m.measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) h]
      congr 1
      funext x
      change g ‖x.1‖ * F x.1 = F (‖x.1‖⁻¹ • x.1) * (g ‖x.1‖ * w ‖x.1‖)
      have hn : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
      have H := hF ‖x.1‖ (‖x.1‖⁻¹ • x.1) hn
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at H
      rw [H]
      ring
    _ = _ := integral_prod_mul (fun u : sphere (0:E) 1 => F u.1) (fun r : Set.Ioi (0:ℝ) => g r.1 * w r.1)
abbrev Eucl (I : Type*) := EuclideanSpace ℝ I

private def weight (d : ℕ) (r : ℝ) := (Real.sqrt (2*Real.pi))⁻¹^d * Real.exp (-(1/2:ℝ)*r^2)

private theorem joint_radial {I : Type*} [Fintype I] (x : Eucl I) :
    jointPdf (EuclideanSpace.measurableEquiv I x) = weight (Fintype.card I) ‖x‖ := by
  classical
  change (∏ i, gaussianPDFReal 0 1 (x i)) = _
  simp only [std_pdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    weight, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

private theorem gaussian_radial_integral {I : Type*} [Fintype I]
    (F : (I → ℝ) → ℝ) :
    (∫ x, F x ∂iid gaussian I) =
      ∫ x : Eucl I, weight (Fintype.card I) ‖x‖ * F (EuclideanSpace.measurableEquiv I x) := by
  have hp : Measurable (jointPdf (I:=I)) := by
    unfold jointPdf
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have hp' : ∀ x : I → ℝ, 0 ≤ jointPdf x := fun x =>
    Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)
  rw [iid_density, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) F]
  simp only [ENNReal.toReal_ofReal (hp' _), smul_eq_mul]
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv I).integral_comp'
    (fun x => jointPdf x * F x)]
  simp only [joint_radial]
private theorem gaussian_sq_integrable : Integrable (fun x : ℝ => x^2) gaussian := by
  by_contra h
  have hz := gaussian_second
  unfold second at hz
  rw [integral_undef h] at hz
  norm_num at hz

private theorem radius_second (I : Type*) [Fintype I] :
    (∫ x : I → ℝ, radius x^2 ∂iid gaussian I) = Fintype.card I := by
  simp_rw [radius_sq]
  rw [integral_finset_sum _ (fun i _ => coordInt gaussian gaussian_sq_integrable i)]
  have hi (i : I) : (∫ x : I → ℝ, x i ^ 2 ∂iid gaussian I) = 1 :=
    (expectation_pull (coordinate gaussian i) (fun t => t^2) (by fun_prop)).trans gaussian_second
  simp [hi]

/-- Uniform probability on the Euclidean unit sphere, as normalized cone surface measure. -/
def sphereLaw (I : Type*) [Fintype I] : Measure (sphere (0 : Eucl I) 1) :=
  let s := (volume : Measure (Eucl I)).toSphere
  (s Set.univ)⁻¹ • s

private theorem radius_euclidean {I : Type*} [Fintype I] (x : Eucl I) :
    radius (EuclideanSpace.measurableEquiv I x) = ‖x‖ := by
  simp only [radius, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rfl

theorem sphereLaw_probability (I : Type*) [Fintype I] [Nonempty I] :
    IsProbabilityMeasure (sphereLaw I) := by
  refine ⟨?_⟩
  have hpos : 0 < Module.finrank ℝ (Eucl I) := Module.finrank_pos
  simp only [sphereLaw, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · rw [Measure.toSphere_apply_univ]
    exact mul_ne_zero (by exact_mod_cast hpos.ne') (measure_ball_pos _ _ zero_lt_one).ne'
  · exact measure_ne_top _ _

private theorem sphere_transfer (I : Type*) [Fintype I] [Nonempty I]
    (F : (I → ℝ) → ℝ)
    (hom : ∀ (r : ℝ) (x : I → ℝ), 0 < r → F (fun i => r*x i) = r^2 * F x) :
    (∫ u : sphere (0 : Eucl I) 1, F (EuclideanSpace.measurableEquiv I u.1) ∂sphereLaw I) *
      Fintype.card I = ∫ x, F x ∂iid gaussian I := by
  let e := EuclideanSpace.measurableEquiv I
  let σ := (volume : Measure (Eucl I)).toSphere
  let c := ∫ r : Set.Ioi (0:ℝ), weight (Fintype.card I) r.1 * r.1^2
    ∂Measure.volumeIoiPow (Module.finrank ℝ (Eucl I)-1)
  have calcF : (∫ x, F x ∂iid gaussian I) = (∫ u : sphere (0 : Eucl I) 1, F (e u.1) ∂σ) * c := by
    rw [gaussian_radial_integral]
    apply separateRadial (volume : Measure (Eucl I)) (weight _) (fun r => r^2) (fun x => F (e x))
    exact fun r x hr => hom r (e x) hr
  have calcR : (Fintype.card I : ℝ) = σ.real Set.univ * c := by
    rw [← radius_second I, gaussian_radial_integral]
    simp only [radius_euclidean]
    have h := separateRadial (volume : Measure (Eucl I)) (weight (Fintype.card I))
      (fun r => r^2) (fun x => ‖x‖^2)
      (by intro r x hr; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow])
    have hu (u : sphere (0 : Eucl I) 1) : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    simpa only [hu, one_pow, integral_const, smul_eq_mul, mul_one] using h
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : σ.real Set.univ ≠ 0 := fun h => hn (by rw [calcR,h,zero_mul])
  change (∫ u : sphere (0 : Eucl I) 1, F (e u.1) ∂(σ Set.univ)⁻¹ • σ) * _ = _
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, calcF,calcR]
  change (σ.real Set.univ)⁻¹ * _ * (σ.real Set.univ * c) = _
  field_simp
  ring

/-- Exact all-dimensional second moment of the explicit cube-shadow facet sum
    on the normalized Euclidean sphere. -/
theorem sphere_second (n : ℕ) (hn : 3 ≤ n) :
    (∫ u : sphere (0 : Eucl (Fin n)) 1, shadow (EuclideanSpace.measurableEquiv (Fin n) u.1)^2
      ∂sphereLaw (Fin n)) =
    4*(n-1:ℝ) + (n-1:ℝ)*(n-2:ℝ)*(4*overlap gaussian) +
      (Real.pi/2)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ) := by
  haveI : NeZero n := ⟨by omega⟩
  have h := sphere_transfer (Fin n) (fun x => shadow x^2)
    (by intro r x hr; dsimp only; rw [shadow_scale, abs_of_pos hr, mul_pow])
  rw [product_second gaussian gaussian_sq_integrable, gaussian_second, gaussian_rayleigh_sq] at h
  simp only [Fintype.card_fin] at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  apply mul_right_cancel₀ hn'
  rw [h]
  ring

def sphereZeta (n : ℕ) : ℝ :=
  ((∫ u : sphere (0 : Eucl (Fin n)) 1, shadow (EuclideanSpace.measurableEquiv (Fin n) u.1)^2
      ∂sphereLaw (Fin n)) - 4*(n-1:ℝ) - (Real.pi/2)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)) /
      ((n-1:ℝ)*(n-2:ℝ))

theorem sphereZeta_value (n : ℕ) (hn : 3 ≤ n) : sphereZeta n = 4*overlap gaussian := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : ((n:ℝ)-1)*((n:ℝ)-2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  unfold sphereZeta
  rw [sphere_second n hn, div_eq_iff hd]
  ring

theorem sphereZeta_independent (n : ℕ) (hn : 3 ≤ n) : sphereZeta n = sphereZeta 3 :=
  (sphereZeta_value n hn).trans (sphereZeta_value 3 (by decide)).symm

section Geometry
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

private theorem det_swap (A : Matrix J K ℝ) (B : Matrix K J ℝ) :
    (1 - A * B).det = (1 - B * A).det := by
  have ht : (Matrix.fromBlocks (1 : Matrix J J ℝ) A (0 : Matrix K J ℝ) 1) *
      (Matrix.fromBlocks (1 - A * B) (0 : Matrix J K ℝ) B 1) =
      (Matrix.fromBlocks (1 : Matrix J J ℝ) (0 : Matrix J K ℝ) B 1) *
      (Matrix.fromBlocks (1 : Matrix J J ℝ) A (0 : Matrix K J ℝ) (1 - B * A)) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [add_comm]
  have hd := congrArg Matrix.det ht
  simpa only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one] using hd

theorem rankOneGram (v : J → ℝ) :
    (1 - Matrix.of (fun i j => v i * v j)).det = 1 - ∑ i, v i ^ 2 := by
  let A : Matrix J Unit ℝ := Matrix.of fun i _ => v i
  let B : Matrix Unit J ℝ := Matrix.of fun _ j => v j
  have h : A*B = Matrix.of (fun i j => v i * v j) := by
    ext i j
    simp [A,B,Matrix.mul_apply]
  rw [← h, det_swap, Matrix.det_unique]
  simp [A,B,Matrix.mul_apply,pow_two]

def projectedAxis (u : J → ℝ) (i k : J) := (if k = i then 1 else 0) - u i * u k

theorem gramEntry (u : J → ℝ) (hu : ∑ k, u k ^ 2 = 1) (i j : J) :
    (∑ k, projectedAxis u i k * projectedAxis u j k) =
      (if i = j then 1 else 0) - u i * u j := by
  have expandTerm (k : J) : projectedAxis u i k * projectedAxis u j k =
      (if k = i then (if k = j then 1 else 0) else 0) -
        (if k = i then u j * u k else 0) - (if k = j then u i * u k else 0) +
        (u i * u j) * u k^2 := by
    unfold projectedAxis
    split_ifs <;> ring
  simp_rw [expandTerm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hu, mul_one]
  ring


theorem facetGram (u : J → ℝ) (hu : ∑ k, u k^2 = 1) (i j : J) (hij : i ≠ j) :
    let s := (Finset.univ.erase i).erase j
    (Matrix.of (fun (a b : s) => ∑ k, projectedAxis u a k * projectedAxis u b k)).det =
      u i^2 + u j^2 := by
  let s := (Finset.univ.erase i).erase j
  change (Matrix.of (fun (a b : s) => ∑ k, projectedAxis u a k * projectedAxis u b k)).det = _
  have hm : Matrix.of (fun (a b : s) => ∑ k, projectedAxis u a k * projectedAxis u b k) =
      1 - Matrix.of (fun (a b : s) => u a * u b) := by
    ext a b
    simp [Matrix.one_apply, gramEntry u hu, Subtype.ext_iff]
  rw [hm, rankOneGram]
  have hi := Finset.sum_erase_add (s := Finset.univ) (a := i) (fun k => u k^2) (Finset.mem_univ i)
  have hj := Finset.sum_erase_add (s := Finset.univ.erase i) (a := j) (fun k => u k^2)
    (by simp [hij.symm])
  have hsum : (∑ a : s, u a^2) = ∑ a ∈ s, u a^2 := Finset.sum_attach s (fun k => u k^2)
  rw [hsum]
  dsimp only [s]
  dsimp only at hi hj
  rw [← hi, ← hj] at hu
  linarith only [hu]

end Geometry

section Hypergeometric
-- A_k is the coefficient of 3F2(1/2,1/2,1/2;1,1;z).
def A : ℕ → ℝ
  | 0 => 1
  | k+1 => A k * (2*(k : ℝ)+1)^3 / (8*((k : ℝ)+1)^3)
def B (k : ℕ) : ℝ := -(2*(k : ℝ)+1) / (2*(k : ℝ)-1) * A k
def T (k : ℕ) : ℝ := B k / ((k : ℝ)+1)
def correction (k : ℕ) : ℝ := -8*(k : ℝ)^2/(3*(2*(k : ℝ)-1))*A k

private theorem telescopeTerm (k : ℕ) :
    T k - B k - A k / 3 = correction (k+1) - correction k := by
  have hp : (k : ℝ)+1 ≠ 0 := by positivity
  have hp' : 2*(k : ℝ)+1 ≠ 0 := by positivity
  have hm : 2*(k : ℝ)-1 ≠ 0 := by
    cases k with
    | zero => norm_num
    | succ m => push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [T, B, correction, A, Nat.cast_add, Nat.cast_one]
  rw [show 2*((k : ℝ)+1)-1 = 2*(k : ℝ)+1 by ring]
  field_simp
  ring

theorem contiguousPartial (m : ℕ) :
    (∑ k ∈ Finset.range m, T k) =
      (∑ k ∈ Finset.range m, B k) + (∑ k ∈ Finset.range m, A k)/3 + correction m := by
  induction m with
  | zero => simp [correction]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    linarith [telescopeTerm k]
end Hypergeometric

end CubeAudit

#print axioms CubeShadow.orderedPairs
#print axioms CubeShadow.fixedEdgeSum
#print axioms CubeAudit.facetGram
#print axioms CubeAudit.product_second
#print axioms CubeAudit.gaussian_second
#print axioms CubeAudit.gaussian_rayleigh
#print axioms CubeAudit.sphereLaw_probability
#print axioms CubeAudit.sphere_second
#print axioms CubeAudit.sphereZeta_independent
#print axioms CubeAudit.contiguousPartial
