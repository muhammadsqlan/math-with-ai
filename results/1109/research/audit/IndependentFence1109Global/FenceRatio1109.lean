import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Coeff

namespace Fence1109

abbrev Seq := ℤ → ℤ

def base : Seq := fun i => if i=0 then 1 else 0
def mulLin (d : ℤ) (f : Seq) : Seq := fun i => f (i-1)+d*f i
def coeffs (ds : List ℤ) : Seq := ds.foldr mulLin base
def Nonnegative (f : Seq) : Prop := ∀ i, 0 ≤ f i
def Strong (f : Seq) : Prop :=
    ∀ i j : ℤ, i≤j → f (i-1)*f (j+1) ≤ f i*f j
def Ratio (f g : Seq) : Prop :=
    ∀ i, f i * g (i+1) ≤ f (i+1) * g i

theorem base_nn : Nonnegative base := by intro i; simp [base]; split <;> omega

theorem base_strong : Strong base := by
  intro i j hij
  by_cases hi : i-1=0
  · have hj : j+1≠0 := by omega
    simp [base,hi,hj,show i≠0 by omega]
  · have h (x : ℤ) : 0 ≤ (if x=0 then 1 else (0:ℤ)) := by split <;> omega
    simpa [base,hi] using mul_nonneg (h i) (h j)

theorem strong_mulLin {f : Seq} {d : ℤ} (hf : Strong f) (hd : 0≤d) :
    Strong (mulLin d f) := by
  intro i j h
  have h₁ := hf i j h
  have h₂ := hf (i-1) (j-1) (by omega)
  have h₃ : f (i-1-1)*f (j+1) ≤ f i*f (j-1) := by
    have ht := hf (i-1) j (by omega)
    by_cases he : i=j
    · subst j
      simpa only [mul_comm (f (i-1)) (f i)] using ht
    · have ht' := hf i (j-1) (by omega)
      rw [show j-1+1=j by omega] at ht'
      exact ht.trans ht'
  have h₄ := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h₁)
  have h₅ := mul_nonneg hd (sub_nonneg.mpr h₃)
  unfold mulLin
  rw [show j+1-1=j by omega, show j-1+1=j by omega] at *
  nlinarith only [h₂,h₄,h₅]

theorem coeffs_nn (ds : List ℤ) (hd : ∀ d ∈ ds, 0≤d) : Nonnegative (coeffs ds) := by
  induction ds with
  | nil => exact base_nn
  | cons d ds ih =>
    intro i
    have h := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    exact add_nonneg (h _) (mul_nonneg (hd d (by simp)) (h _))

theorem coeffs_strong (ds : List ℤ) (hd : ∀ d ∈ ds, 0≤d) : Strong (coeffs ds) := by
  induction ds with
  | nil => exact base_strong
  | cons d ds ih =>
    exact strong_mulLin (ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))) (hd d (by simp))

theorem mulLin_comm (a b : ℤ) (f : Seq) :
    mulLin a (mulLin b f) = mulLin b (mulLin a f) := by
  funext i
  unfold mulLin
  ring

theorem coeffs_focus (pre suffix : List ℤ) (d : ℤ) :
    coeffs (pre ++ d::suffix) = mulLin d (coeffs (pre ++ suffix)) := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    change mulLin a (coeffs (as++d::suffix)) = mulLin d (mulLin a (coeffs (as++suffix)))
    rw [ih,mulLin_comm]

theorem single_replace {f : Seq} (hf : Strong f) {b d : ℤ} (hbd : b≤d) :
    Ratio (mulLin b f) (mulLin d f) := by
  intro i
  have h := mul_nonneg (a := d-b) (sub_nonneg.mpr hbd) (sub_nonneg.mpr (hf i i le_rfl))
  unfold mulLin
  rw [show i+1-1=i by omega]
  nlinarith only [h]

theorem ratio_trans {f g h : Seq} (hf : Nonnegative f) (hg : Nonnegative g)
    (hh : Nonnegative h) (hfg : Ratio f g) (hgh : Ratio g h) (hmono : ∀ i, f i ≤ g i) : Ratio f h := by
  intro i
  by_cases hz : g i = 0
  · have hz' : f i = 0 := by linarith [hmono i,hf i]
    rw [hz',zero_mul]
    exact mul_nonneg (hf _) (hh _)
  · have hp : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hz)
    have hm₁ := mul_le_mul_of_nonneg_right (hgh i) (hf i)
    have hm₂ := mul_le_mul_of_nonneg_right (hfg i) (hh i)
    apply (mul_le_mul_right hp).mp
    nlinarith only [hm₁,hm₂]


inductive Bounded : List ℤ → List ℤ → Prop
  | nil : Bounded [] []
  | cons {b d : ℤ} {bs ds : List ℤ} : 0≤b → b≤d → Bounded bs ds →
      Bounded (b::bs) (d::ds)

theorem bounds_left {bs ds : List ℤ} (h : Bounded bs ds) : ∀ x∈bs, 0≤x := by
  induction h with
  | nil => simp
  | cons hb hbd h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hb
    · exact ih x hx

theorem bounds_right {bs ds : List ℤ} (h : Bounded bs ds) : ∀ x∈ds, 0≤x := by
  induction h with
  | nil => simp
  | cons hb hbd h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hb.trans hbd
    · exact ih x hx

theorem coeffs_monotone {bs ds : List ℤ} (h : Bounded bs ds) :
    ∀ i, coeffs bs i ≤ coeffs ds i := by
  induction h with
  | nil => intro i; exact le_rfl
  | @cons b d bs ds hb hbd h ih =>
    intro i
    change coeffs bs (i-1)+b*coeffs bs i ≤ coeffs ds (i-1)+d*coeffs ds i
    exact add_le_add (ih _) (mul_le_mul hbd (ih _) (coeffs_nn bs (bounds_left h) _) (hb.trans hbd))

theorem bounded_pre {bs ds : List ℤ} (h : Bounded bs ds) (pre : List ℤ)
    (hp : ∀ x∈pre, 0≤x) : Bounded (pre++bs) (pre++ds) := by
  induction pre with
  | nil => exact h
  | cons a pre ih =>
    exact Bounded.cons (hp a (by simp)) le_rfl (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)))

/-- Sharp monotonicity for all zero and positive allowed factor constants. -/
theorem ratio_bounded_pre {bs ds : List ℤ} (h : Bounded bs ds) (pre : List ℤ)
    (hp : ∀ x∈pre, 0≤x) : Ratio (coeffs (pre++bs)) (coeffs (pre++ds)) := by
  induction h generalizing pre with
  | nil => intro i; rw [mul_comm]
  | @cons b d bs ds hb hbd h ih =>
    let f := coeffs (pre++b::bs)
    let g := coeffs (pre++b::ds)
    let k := coeffs (pre++d::ds)
    have hh := bounded_pre h (pre++[b]) (by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hp x hx
      · have he : x=b := by simpa using hx
        rwa [he])
    have hbds : ∀ x∈pre++ds, 0≤x := by
      intro x hx
      exact (List.mem_append.mp hx).elim (hp x) (bounds_right h x)
    apply @ratio_trans f g k
    · exact coeffs_nn _ (by simpa only [List.append_assoc, List.singleton_append] using bounds_left hh)
    · exact coeffs_nn _ (by simpa only [List.append_assoc, List.singleton_append] using bounds_right hh)
    · apply coeffs_nn
      intro x hx
      simp only [k] at *
      rcases List.mem_append.mp hx with hx|hx
      · exact hp x hx
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact hb.trans hbd
        · exact bounds_right h x hx
    · have hu := ih (pre++[b]) (by
        intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact hp x hx
        · have he : x=b := by simpa using hx
          rwa [he])
      simpa only [List.append_assoc,List.singleton_append,f,g] using hu
    · unfold g k
      rw [coeffs_focus,coeffs_focus]
      exact single_replace (coeffs_strong _ hbds) hbd
    · simpa only [List.append_assoc,List.singleton_append,f,g] using coeffs_monotone hh

theorem ratio_bounded {bs ds : List ℤ} (h : Bounded bs ds) : Ratio (coeffs bs) (coeffs ds) :=
  ratio_bounded_pre h [] (by simp)

def sumSeq (ss : List Seq) : Seq := fun i => (ss.map fun f => f i).sum

theorem sum_ratio {ss : List Seq} {g : Seq} (h : ∀ f ∈ ss, Ratio f g) :
    Ratio (sumSeq ss) g := by
  induction ss with
  | nil => intro i; simp [sumSeq]
  | cons f ss ih =>
    intro i
    have hf := h f (by simp) i
    have hh := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) i
    change (f i + sumSeq ss i)*g (i+1) ≤ (f (i+1)+sumSeq ss (i+1))*g i
    rw [add_mul,add_mul]
    exact add_le_add hf hh

theorem sharp_sum_of_products (p : List (List ℤ)) (d : List ℤ)
    (h : ∀ b ∈ p, Bounded b d) :
    Ratio (sumSeq (p.map coeffs)) (coeffs d) := by
  apply sum_ratio
  intro f hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  exact ratio_bounded (h b hb)

#print axioms coeffs_strong
#print axioms ratio_bounded
#print axioms sharp_sum_of_products
end Fence1109
