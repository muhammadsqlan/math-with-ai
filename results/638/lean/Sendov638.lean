import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

open Polynomial
namespace Sendov638

private theorem distances {k l u d : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hlu : l ≤ u) (hk2 : k ≤ 2/5) (hprod : l*u ≤ 5/9 - 4*k/3)
    (htri : 2*k ≤ l+u) (hdt : d ≤ 3*k+l)
    (hid : 2*d^2 = 5*l^2 - 3*u^2 + 30*k^2) : d ≤ 4/3 := by
  have hll : l*l ≤ l*u := mul_le_mul_of_nonneg_left hlu hl
  by_cases hs : k ≤ 1/3
  · have hsq : l*l ≤ u*u := mul_self_le_mul_self hl hlu
    have h1 : d^2 ≤ 15*k^2 + l*u := by nlinarith only [hid, hsq, hll]
    have h2 : 0 ≤ (1/3-k)*(15*k+11/3) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [h1, hprod, h2, sq_nonneg (d-4/3)]
  · have h2 : 0 ≤ (k-1/3)*(7/15-k) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : (4*k-4/3)^2 ≤ k^2 - l*u := by nlinarith only [hprod, h2]
    have h4 : l ≤ k := by
      by_contra! hn
      nlinarith only [hll, h3, sq_nonneg (4*k-4/3),
        mul_pos (sub_pos.mpr hn) (show 0 < l+k by linarith)]
    have h5 : (4*k-4/3)^2 ≤ (k-l)^2 := by
      nlinarith only [h3, mul_nonneg hl (sub_nonneg.mpr htri)]
    by_contra! hn
    have h6 : 0 < (4*k-4/3 - (k-l)) * (4*k-4/3 + (k-l)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [h5, h6]

private theorem cassini (k s : ℂ) (horder : ‖s-k‖ ≤ ‖s+k‖)
    (hk : ‖k‖ ≤ 2/5) (hs : ‖s^2-k^2‖ ≤ 5/9-4*‖k‖/3) :
    ‖4*k-s‖ ≤ 4/3 := by
  apply distances (norm_nonneg k) (norm_nonneg (s-k)) horder hk
  · rw [← norm_mul, show (s-k)*(s+k)=s^2-k^2 by ring]
    exact hs
  · have h := norm_sub_le (s+k) (s-k)
    rw [show s+k-(s-k)=2*k by ring, norm_mul] at h
    simpa [add_comm] using h
  · have h := norm_sub_le (3*k) (s-k)
    rw [show 3*k-(s-k)=4*k-s by ring, norm_mul] at h
    simpa using h
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring

private theorem chooseOffset (k e : ℂ) (hk : ‖k‖ ≤ 2/5)
    (he : ‖e‖ ≤ 5/9-4*‖k‖/3) :
    ∃ s : ℂ, s^2 = k^2+e ∧ ‖4*k-s‖ ≤ 4/3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k^2+e) zero_lt_two
  have pick (t : ℂ) (ht : t^2 = k^2+e) (ho : ‖t-k‖ ≤ ‖t+k‖) :
      ‖4*k-t‖ ≤ 4/3 := by
    apply cassini k t ho hk
    simpa [ht] using he
  rcases le_total ‖s-k‖ ‖s+k‖ with h|h
  · exact ⟨s, hs, pick s hs h⟩
  · have hn : (-s)^2=k^2+e := by simpa using hs
    refine ⟨-s, hn, pick (-s) hn ?_⟩
    simpa only [show -s-k=-(s+k) by ring, show -s+k=-(s-k) by ring, norm_neg] using h

private noncomputable def mean4 (u v w x : ℂ) : ℂ := (u+v+w+x)/4

private noncomputable def err (u v w x b : ℂ) : ℂ :=
  ((u-b)^2+(v-b)^2+(w-b)^2+(x-b)^2)/20

private theorem fourNorm (u v w x : ℂ) : ‖u+v+w+x‖ ≤ ‖u‖+‖v‖+‖w‖+‖x‖ := by
  linarith only [norm_add_le u v, norm_add_le (u+v) w, norm_add_le (u+v+w) x]

private theorem variance (u v w x : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖err u v w x (mean4 u v w x)‖ ≤ (1-‖mean4 u v w x‖^2)/5 := by
  let b := mean4 u v w x
  have hvv : ‖u-b‖^2+‖v-b‖^2+‖w-b‖^2+‖x-b‖^2 =
      ‖u‖^2+‖v‖^2+‖w‖^2+‖x‖^2-4*‖b‖^2 := by
    simp only [b, mean4, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have he := fourNorm ((u-b)^2) ((v-b)^2) ((w-b)^2) ((x-b)^2)
  simp only [norm_pow] at he
  change ‖err u v w x b‖ ≤ (1-‖b‖^2)/5
  rw [err, norm_div]
  norm_num only [Complex.norm_ofNat]
  have sq1 (y : ℂ) (hy : ‖y‖ ≤ 1) : ‖y‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+‖y‖ by positivity)]
  linarith only [he, hvv, sq1 u hu, sq1 v hv, sq1 w hw, sq1 x hx]

private noncomputable def quintic (a u v w x : ℂ) : ℂ[X] :=
  (X - C a) * ((X - C u) * ((X - C v) * ((X - C w) * (X - C x))))

private theorem thirdValue (a u v w x y : ℂ) :
    ((quintic a u v w x).derivative.derivative.derivative).eval y =
    60*((y-mean4 u v w x-(a-mean4 u v w x)/5)^2-
        ((a-mean4 u v w x)/5)^2-err u v w x (mean4 u v w x)) := by
  simp [quintic, derivative_mul, derivative_add, mean4, err]
  ring

private theorem listed (a u v w x : ℂ) (ha : ‖a‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ∃ y : ℂ, (quintic a u v w x).derivative.derivative.derivative.eval y=0 ∧
      ‖a-y‖ ≤ 4/3 := by
  let b := mean4 u v w x
  let k := (a-b)/5
  have hb : ‖b‖ ≤ 1 := by
    dsimp only [b, mean4]
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [fourNorm u v w x, hu, hv, hw, hx]
  have ht : 5*‖k‖ ≤ 1+‖b‖ := by
    dsimp only [k]
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [norm_sub_le a b, ha]
  have he : ‖err u v w x b‖ ≤ (1-‖b‖^2)/5 := variance u v w x hu hv hw hx
  obtain ⟨s, hs, hdist⟩ := chooseOffset k (err u v w x b)
    (by linarith only [ht,hb]) (by nlinarith only [he,ht,sq_nonneg (‖b‖-2/3)])
  refine ⟨b+k+s, ?_, ?_⟩
  · rw [thirdValue]
    change 60*((b+k+s-b-k)^2-k^2-err u v w x b)=0
    rw [show b+k+s-b-k=s by ring, hs]
    ring
  · rw [show a-(b+k+s)=4*k-s by dsimp only [k]; ring]
    exact hdist

theorem quinticThird (p : ℂ[X]) (hp : p.natDegree = 5)
    (hD : ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ 1) (a : ℂ) (ha : p.eval a = 0) :
    ∃ y : ℂ, p.derivative.derivative.derivative.eval y = 0 ∧ ‖a-y‖ ≤ (4:ℝ)/3 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hc : p.roots.card = 5 := by
    simpa [hp] using (natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem ((mem_roots hp0).2 ha)
  rw [hm, Multiset.card_cons] at hc
  obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < m.card by omega)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hu
  rw [ht, Multiset.card_cons] at hc
  obtain ⟨v,w,x,ht3⟩ := Multiset.card_eq_three.mp (show t.card=3 by omega)
  have hd (z : ℂ) (hz : z ∈ p.roots) : ‖z‖ ≤ 1 := hD z ((mem_roots hp0).1 hz)
  obtain ⟨y, hy, hdist⟩ := listed a u v w x (hD a ha)
    (hd u (by simp [hm,ht,ht3])) (hd v (by simp [hm,ht,ht3]))
    (hd w (by simp [hm,ht,ht3])) (hd x (by simp [hm,ht,ht3]))
  refine ⟨y, ?_, hdist⟩
  have hfac : p = C p.leadingCoeff * quintic a u v w x := by
    calc
      p = _ := eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
      _ = _ := by simp [hm,ht,ht3,quintic,Multiset.insert_eq_cons]
  conv_lhs => rw [hfac]
  simp only [derivative_C_mul, eval_mul, eval_C, hy, mul_zero]

noncomputable def witness : ℂ[X] :=
  (X-1)*(X^2+C ((4:ℂ)/3)*X+1)^2

private theorem quadOnCircle (z : ℂ) (h : z^2+(4/3)*z+1=0) : ‖z‖ ≤ 1 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hn : z.im ≠ 0 := by
    intro hz
    rw [hz] at hr
    nlinarith only [hr, sq_nonneg (z.re+2/3)]
  have hz : (2*z.re+4/3)*z.im=0 := by nlinarith only [hi]
  have he : 2*z.re+4/3=0 := (mul_eq_zero.mp hz).resolve_right hn
  have hx : z.re = -2/3 := by linarith
  rw [hx] at hr
  have hnorm : ‖z‖^2=1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hx]
    nlinarith only [hr]
  nlinarith only [hnorm, sq_nonneg (‖z‖-1)]

theorem sharpWitness :
    witness.natDegree=5 ∧ (∀ z : ℂ, witness.eval z = 0 → ‖z‖ ≤ 1) ∧
      witness.eval 1=0 ∧ ∀ y : ℂ,
        witness.derivative.derivative.derivative.eval y=0 ↔ y=-(1/3:ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold witness
    compute_degree!
  · intro z hz
    simp only [witness, eval_mul, eval_sub, eval_X, eval_one, eval_pow, eval_add,
      eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero] at hz
    rcases hz with rfl|h
    · simp
    · exact quadOnCircle z h
  · simp [witness]
  · intro y
    have h : witness.derivative.derivative.derivative.eval y=60*(y+1/3)^2 := by
      simp [witness, derivative_mul, derivative_add, derivative_pow, derivative_sub]
      ring
    rw [h]
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), add_eq_zero_iff_eq_neg]
    norm_num

theorem radius_iff (R : ℝ) :
    (∀ p : ℂ[X], p.natDegree = 5 →
      (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ 1) →
      ∀ a : ℂ, p.eval a = 0 →
        ∃ y : ℂ, p.derivative.derivative.derivative.eval y = 0 ∧ ‖a-y‖ ≤ R)
      ↔ (4:ℝ)/3 ≤ R := by
  constructor
  · intro hR
    obtain ⟨hp,hD,ha,hy⟩ := sharpWitness
    obtain ⟨y,he,hd⟩ := hR witness hp hD 1 ha
    rw [(hy y).1 he] at hd
    have hn : ‖(1:ℂ) - -(1/3:ℂ)‖ = (4:ℝ)/3 := by
      rw [show (1:ℂ) - -(1/3:ℂ) = 4/3 by ring, norm_div]
      norm_num
    rwa [hn] at hd
  · intro hR p hp hD a ha
    obtain ⟨y,h,hd⟩ := quinticThird p hp hD a ha
    exact ⟨y,h,hd.trans hR⟩

#print axioms radius_iff
end Sendov638
