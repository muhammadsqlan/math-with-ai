import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Totient

/-!
# Extremal good slopes modulo twice an odd prime

The main theorem is `GoodSlopes787.odd_prime_theorem`. A slope is good when adding its
multiple of the input to the output of a permutation gives a bijection. CRT carries
this definition from the residue ring to a product without changing cardinalities.

The definitions, the general field lemma `fiberRigid`, the inverse `normalPerm`,
and `parameter_count` follow the original Chat 787 certificate. The remaining
arguments complete the finite classification and the count on the residue ring.
-/

namespace GoodSlopes787

abbrev R (q : ℕ) := ZMod (2*q)
abbrev P (q : ℕ) := (ZMod q)ˣ × (ZMod 2 → ZMod q) × (ZMod q → ZMod 2)

noncomputable def goodSet {q : ℕ} [NeZero q]
    (f : Equiv.Perm (R q)) : Finset (R q) := by
  classical
  exact Finset.univ.filter (fun m => Function.Bijective (fun x => f x + m*x))

abbrev Ext (q : ℕ) [NeZero q] :=
  {f : Equiv.Perm (R q) // (goodSet f).card = q-1}

def model {q : ℕ} (p : P q) (u : ZMod 2 × ZMod q) : ZMod 2 × ZMod q :=
  let e := u.1 + p.2.2 u.2
  (e, (p.1 : ZMod q) * u.2 + p.2.1 e)

def claim (q : ℕ) [Fact q.Prime] [NeZero q] (h : Nat.Coprime 2 q) : Prop := by
  classical
  let C := ZMod.chineseRemainder h
  exact (∀ f : Equiv.Perm (R q), (goodSet f).card ≤ q-1) ∧
    (∃ E : P q ≃ Ext q, ∀ p x, C ((E p).1 x) = model p (C x)) ∧
    Fintype.card (Ext q) = 2^q * q^2 * (q-1)


theorem fiberRigid {I K : Type*} [Field K] (t y : I → K) (d : K)
    (two : ∃ i j, t i ≠ t j)
    (good : ∀ b, b ≠ d → Function.Injective (fun i => y i + b * t i)) :
    ∃ c, ∀ i, y i + d * t i = c := by
  have pair (i j : I) (h : t i ≠ t j) :
      y i + d * t i = y j + d * t j := by
    let b := (y j - y i) / (t i - t j)
    have e : b * (t i - t j) = y j - y i :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have eqn : y i + b * t i = y j + b * t j := calc
      y i + b * t i = y i + (b * (t i - t j) + b * t j) := by
        rw [mul_sub, sub_add_cancel]
      _ = (y j - y i + y i) + b * t j := by
        rw [e, ← add_assoc, add_comm (y i) (y j - y i)]
      _ = _ := by rw [sub_add_cancel]
    have same : b = d := by
      by_contra ne
      exact h (congrArg t (good b ne eqn))
    simpa only [same] using eqn
  obtain ⟨i, j, hij⟩ := two
  refine ⟨y i + d * t i, fun k => ?_⟩
  by_cases h : t k = t i
  · exact (pair k j (fun e => hij (h.symm.trans e))).trans (pair i j hij).symm
  · exact pair k i h

noncomputable def normalPerm {q : ℕ} [Fact q.Prime] (p : P q) :
    Equiv.Perm (ZMod 2 × ZMod q) where
  toFun := model p
  invFun z :=
    let t : ZMod q := (↑(p.1⁻¹) : ZMod q) * (z.2 - p.2.1 z.1)
    (z.1 - p.2.2 t, t)
  left_inv := by
    rintro ⟨s,t⟩
    simp only [model, add_sub_cancel_right, sub_add_cancel, ← mul_assoc,
      Units.inv_mul, Units.mul_inv, one_mul]
  right_inv := by
    rintro ⟨e,y⟩
    simp only [model, add_sub_cancel_right, sub_add_cancel, ← mul_assoc,
      Units.inv_mul, Units.mul_inv, one_mul]

theorem parameter_count (q : ℕ) [Fact q.Prime] [NeZero q] :
    Fintype.card (P q) = 2^q * q^2 * (q-1) := by
  classical
  simp [P, Fintype.card_units, Fintype.card_fun, Fintype.card_prod, ZMod.card,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

open scoped BigOperators
open Function
abbrev X (q : ℕ) := ZMod 2 × ZMod q
variable {q : ℕ} [NeZero q]
def shift (f : Equiv.Perm (X q)) (m x : X q) : X q := f x + m * x

noncomputable def prodSlopes (f : Equiv.Perm (X q)) : Finset (X q) := by
  classical
  exact Finset.univ.filter (fun m => Bijective (shift f m))

noncomputable def evenSlopes (f : Equiv.Perm (X q)) : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter (fun b => Bijective (shift f (0,b)))

@[simp] theorem mem_prodSlopes (f : Equiv.Perm (X q)) (m : X q) :
    m ∈ prodSlopes f ↔ Bijective (shift f m) := by
  classical
  simp [prodSlopes]

@[simp] theorem mem_evenSlopes (f : Equiv.Perm (X q)) (b : ZMod q) :
    b ∈ evenSlopes f ↔ Bijective (shift f (0,b)) := by
  classical
  simp [evenSlopes]

/-- Summing the parity coordinate detects the odd slopes. -/
theorem paritySum (h : Nat.Coprime 2 q) : (∑ x : X q, x.1) = 1 := by
  have hm : q % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp h)
  have hcast : (q : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod q 2, hm, Nat.cast_one]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hcast, one_mul]
  decide

theorem even_of_good (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) {m : X q}
    (hm : Bijective (shift f m)) : m.1 = 0 := by
  have hs := (Equiv.ofBijective (shift f m) hm).sum_comp Prod.fst
  change (∑ x : X q, ((f x).1 + m.1 * x.1)) = ∑ x : X q, x.1 at hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp f Prod.fst, paritySum h,
    mul_one] at hs
  exact add_eq_left.mp hs

def evenEmbedding (q : ℕ) : ZMod q ↪ X q :=
  ⟨fun b => (0,b), fun _ _ h => congrArg Prod.snd h⟩

theorem prodSlopes_eq_map (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) :
    prodSlopes f = (evenSlopes f).map (evenEmbedding q) := by
  classical
  ext ⟨u,b⟩
  constructor
  · intro hb
    have hu : u = 0 := even_of_good h f ((mem_prodSlopes _ _).mp hb)
    subst u
    exact Finset.mem_map.mpr ⟨b, (mem_evenSlopes _ _).mpr ((mem_prodSlopes _ _).mp hb), rfl⟩
  · intro hb
    obtain ⟨c,hc,hcb⟩ := Finset.mem_map.mp hb
    rw [← hcb]
    exact (mem_prodSlopes _ _).mpr ((mem_evenSlopes _ _).mp hc)

theorem prodSlopes_card (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) :
    (prodSlopes f).card = (evenSlopes f).card := by
  rw [prodSlopes_eq_map h, Finset.card_map]

/-- Input field coordinate of the unique point with output `(e,y)`. -/
def inputT (f : Equiv.Perm (X q)) (e : ZMod 2) (y : ZMod q) : ZMod q :=
  (f.symm (e,y)).2

theorem injective_projection (f : Equiv.Perm (X q)) (e : ZMod 2) {b : ZMod q}
    (hb : b ∈ evenSlopes f) : Injective (fun y => y + b * inputT f e y) := by
  intro y z hyz
  have hxy : shift f (0,b) (f.symm (e,y)) = shift f (0,b) (f.symm (e,z)) := by
    apply Prod.ext
    · simp [shift]
    · simpa [shift, inputT] using hyz
  exact congrArg Prod.snd (f.symm.injective (((mem_evenSlopes _ _).mp hb).1 hxy))

variable [Fact q.Prime]

theorem fiber_two (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) (e : ZMod 2) :
    ∃ y z, inputT f e y ≠ inputT f e z := by
  classical
  by_contra! hall
  have hi : Injective (fun y : ZMod q => (f.symm (e,y)).1) := by
    intro y z he
    exact congrArg Prod.snd (f.symm.injective (Prod.ext he (hall y z)))
  have hn := Fintype.card_le_of_injective _ hi
  simp only [ZMod.card] at hn
  have hp := (Fact.out : q.Prime).two_le
  have ho := Nat.odd_iff.mp (Nat.coprime_two_left.mp h)
  omega

theorem missing_even (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) :
    ∃ d : ZMod q, d ∉ evenSlopes f := by
  classical
  by_contra! hall
  obtain ⟨c,hc⟩ := fiberRigid (inputT f 0) id 0 (fiber_two h f 0)
    (fun b _ => injective_projection f 0 (hall b))
  have h0 := hc 0
  have h1 := hc 1
  simp only [id_eq, zero_mul, add_zero] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

theorem extremal_bound (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q)) :
    (prodSlopes f).card ≤ q-1 := by
  classical
  obtain ⟨d,hd⟩ := missing_even h f
  have hs : evenSlopes f ⊆ Finset.univ.erase d := by
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun e => hd (e ▸ hb), Finset.mem_univ _⟩
  rw [prodSlopes_card h]
  simpa [Finset.card_erase_of_mem, ZMod.card] using Finset.card_le_card hs

theorem only_missing (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q))
    (he : (prodSlopes f).card = q-1) :
    ∃ d : ZMod q, ∀ b, b ∈ evenSlopes f ↔ b ≠ d := by
  classical
  rw [prodSlopes_card h] at he
  have hpos := (Fact.out : q.Prime).pos
  have hc : (evenSlopes f)ᶜ.card = 1 := by
    rw [Finset.card_compl, ZMod.card, he]
    omega
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hc
  refine ⟨d, fun b => ?_⟩
  have hh : b ∈ (evenSlopes f)ᶜ ↔ b = d := by rw [hd, Finset.mem_singleton]
  simpa only [Finset.mem_compl, not_not] using not_congr hh

/-- The one missing even slope makes each output-parity class an affine line. -/
theorem model_of_extremal (h : Nat.Coprime 2 q) (f : Equiv.Perm (X q))
    (he : (prodSlopes f).card = q-1) : ∃ p : P q, f = normalPerm p := by
  classical
  obtain ⟨d,hd⟩ := only_missing h f he
  have h0 : (0 : ZMod q) ∈ evenSlopes f := by
    apply (mem_evenSlopes _ _).mpr
    have hfun : shift f (0,0) = (f : X q → X q) := by
      funext x
      change f x + (0 : X q)*x = f x
      simp
    rw [hfun]
    exact f.bijective
  have ha : -d ≠ 0 := neg_ne_zero.mpr (Ne.symm ((hd 0).mp h0))
  have hf (e : ZMod 2) : ∃ c : ZMod q, ∀ y, y + d * inputT f e y = c :=
    fiberRigid (inputT f e) id d (fiber_two h f e)
      (fun b hb => injective_projection f e ((hd b).mpr hb))
  choose c hc using hf
  have line (x : X q) : (f x).2 + d * x.2 = c (f x).1 := by
    simpa [inputT] using hc (f x).1 (f x).2
  have distinct (t : ZMod q) : (f (0,t)).1 ≠ (f (1,t)).1 := by
    intro heq
    have hsecond : (f (0,t)).2 = (f (1,t)).2 := by
      apply add_right_cancel (b := d*t)
      exact (line (0,t)).trans ((congrArg c heq).trans (line (1,t)).symm)
    have hh : (0 : ZMod 2) = 1 := congrArg Prod.fst (f.injective (Prod.ext heq hsecond))
    exact zero_ne_one hh
  let label (t : ZMod q) := (f (0,t)).1
  have cases₂ : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have other : ∀ i j : ZMod 2, i ≠ j → j = 1+i := by decide
  have first (s : ZMod 2) (t : ZMod q) : (f (s,t)).1 = s + label t := by
    rcases cases₂ s with rfl | rfl
    · simp [label]
    · exact other _ _ (distinct t)
  let p : P q := (Units.mk0 (-d) ha, c, label)
  refine ⟨p, Equiv.ext (fun ⟨s,t⟩ => Prod.ext (first s t) ?_)⟩
  change (f (s,t)).2 = (-d)*t + c (s+label t)
  rw [← first, ← line (s,t), neg_mul]
  rw [add_comm (f (s,t)).2 (d*t), neg_add_cancel_left]

omit [NeZero q] in
theorem normal_shift (p : P q) (b : ZMod q) (x : X q) :
    shift (normalPerm p) (0,b) x =
      (x.1 + p.2.2 x.2, ((p.1 : ZMod q)+b)*x.2 + p.2.1 (x.1+p.2.2 x.2)) := by
  rcases x with ⟨s,t⟩
  apply Prod.ext
  · change s+p.2.2 t+0*s = s+p.2.2 t
    simp
  · change (p.1 : ZMod q)*t+p.2.1 (s+p.2.2 t)+b*t = ((p.1 : ZMod q)+b)*t+p.2.1 (s+p.2.2 t)
    rw [add_mul, add_right_comm]

theorem normal_even_iff (p : P q) (b : ZMod q) :
    b ∈ evenSlopes (normalPerm p) ↔ b ≠ -(p.1 : ZMod q) := by
  classical
  rw [mem_evenSlopes]
  constructor
  · intro hb hba
    have hz : (p.1 : ZMod q) + b = 0 := by rw [hba, add_neg_cancel]
    let x (t : ZMod q) : X q := (-p.2.2 t,t)
    have same (t : ZMod q) : shift (normalPerm p) (0,b) (x t) = (0,p.2.1 0) := by
      simp only [normal_shift, x, neg_add_cancel, hz, zero_mul, zero_add]
    have eqx := hb.1 ((same 0).trans (same 1).symm)
    exact zero_ne_one (congrArg Prod.snd eqx)
  · intro hb
    have hab : (p.1 : ZMod q)+b ≠ 0 := by
      intro eqz
      exact hb ((add_eq_zero_iff_neg_eq.mp eqz).symm)
    let p' : P q := (Units.mk0 ((p.1 : ZMod q)+b) hab, p.2)
    have heq : shift (normalPerm p) (0,b) = (normalPerm p' : X q → X q) := by
      funext x
      exact normal_shift p b x
    rw [heq]
    exact (normalPerm p').bijective

theorem normal_good_iff (h : Nat.Coprime 2 q) (p : P q) (m : X q) :
    m ∈ prodSlopes (normalPerm p) ↔ m.1 = 0 ∧ m.2 ≠ -(p.1 : ZMod q) := by
  rcases m with ⟨u,b⟩
  constructor
  · intro hm
    have hu : u = 0 := even_of_good h _ ((mem_prodSlopes _ _).mp hm)
    subst u
    exact ⟨rfl, (normal_even_iff p b).mp ((mem_evenSlopes _ _).mpr ((mem_prodSlopes _ _).mp hm))⟩
  · rintro ⟨hu,hb⟩
    change u = 0 at hu
    subst u
    exact (mem_prodSlopes _ _).mpr ((mem_evenSlopes _ _).mp ((normal_even_iff p b).mpr hb))

theorem normal_extremal (h : Nat.Coprime 2 q) (p : P q) :
    (prodSlopes (normalPerm p)).card = q-1 := by
  classical
  have e : evenSlopes (normalPerm p) = Finset.univ.erase (-(p.1 : ZMod q)) := by
    ext b
    simp only [normal_even_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [prodSlopes_card h, e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card]

omit [NeZero q] in
theorem normal_injective : Injective (normalPerm (q := q)) := by
  rintro ⟨a,c,h⟩ ⟨a',c',h'⟩ heq
  have evalAt (s : ZMod 2) (t : ZMod q) :
      model (a,c,h) (s,t) = model (a',c',h') (s,t) :=
    congrArg (fun f : Equiv.Perm (X q) => f (s,t)) heq
  have hEq : h = h' := by
    funext t
    simpa [model] using congrArg Prod.fst (evalAt 0 t)
  subst h'
  have cEq : c = c' := by
    funext e
    simpa [model] using congrArg Prod.snd (evalAt (e-h 0) 0)
  subst c'
  have aEq : a = a' := by
    apply Units.ext
    simpa [model] using congrArg Prod.snd (evalAt 0 1)
  subst a'
  rfl

def toProd (h : Nat.Coprime 2 q) : Equiv.Perm (R q) ≃ Equiv.Perm (X q) :=
  (ZMod.chineseRemainder h).toEquiv.permCongr

omit [Fact q.Prime] in
theorem good_crt (h : Nat.Coprime 2 q) (f : Equiv.Perm (R q)) (m : R q) :
    m ∈ goodSet f ↔ ZMod.chineseRemainder h m ∈ prodSlopes (toProd h f) := by
  classical
  let C := ZMod.chineseRemainder h
  let g (x : R q) := f x + m*x
  have conj : shift (toProd h f) (C m) = C.toEquiv ∘ g ∘ C.toEquiv.symm := by
    funext x
    change C (f (C.symm x)) + C m * x = C (f (C.symm x) + m*C.symm x)
    rw [map_add, map_mul, C.apply_symm_apply]
  rw [mem_prodSlopes]
  change m ∈ goodSet f ↔ Bijective (shift (toProd h f) (C m))
  rw [conj, Equiv.comp_bijective, Equiv.bijective_comp]
  simp [goodSet, g]

omit [Fact q.Prime] in
theorem card_crt (h : Nat.Coprime 2 q) (f : Equiv.Perm (R q)) :
    (goodSet f).card = (prodSlopes (toProd h f)).card := by
  classical
  let E := (ZMod.chineseRemainder h).toEquiv.toEmbedding
  have eqSets : (goodSet f).map E = prodSlopes (toProd h f) := by
    ext x
    obtain ⟨m,rfl⟩ := (ZMod.chineseRemainder h).surjective x
    change E m ∈ (goodSet f).map E ↔ _
    rw [Finset.mem_map']
    exact good_crt h f m
  rw [← eqSets, Finset.card_map]

noncomputable def fromParams (h : Nat.Coprime 2 q) (p : P q) : Ext q :=
  ⟨(toProd h).symm (normalPerm p), by
    rw [card_crt h, Equiv.apply_symm_apply]
    exact normal_extremal h p⟩

theorem params_bijective (h : Nat.Coprime 2 q) : Bijective (fromParams h) := by
  constructor
  · intro p p' he
    have hh := congrArg (fun f : Ext q => toProd h f.val) he
    apply normal_injective
    simpa only [fromParams, Equiv.apply_symm_apply] using hh
  · rintro ⟨f, he⟩
    rw [card_crt h] at he
    obtain ⟨p,hp⟩ := model_of_extremal h (toProd h f) he
    refine ⟨p, Subtype.ext ?_⟩
    change (toProd h).symm (normalPerm p) = f
    rw [← hp, Equiv.symm_apply_apply]

noncomputable def parametrization (h : Nat.Coprime 2 q) : P q ≃ Ext q :=
  Equiv.ofBijective (fromParams h) (params_bijective h)

theorem params_crt (h : Nat.Coprime 2 q) (p : P q) (x : R q) :
    ZMod.chineseRemainder h ((parametrization h p).val x) = model p (ZMod.chineseRemainder h x) := by
  let C := ZMod.chineseRemainder h
  change C (C.symm (model p (C x))) = model p (C x)
  exact C.apply_symm_apply _

theorem params_good (h : Nat.Coprime 2 q) (p : P q) (m : R q) :
    m ∈ goodSet (parametrization h p).val ↔
      (ZMod.chineseRemainder h m).1 = 0 ∧ (ZMod.chineseRemainder h m).2 ≠ -(p.1 : ZMod q) := by
  rw [good_crt h]
  change _ ∈ prodSlopes (toProd h ((toProd h).symm (normalPerm p))) ↔ _
  rw [Equiv.apply_symm_apply]
  exact normal_good_iff h p _

theorem complete (h : Nat.Coprime 2 q) : claim q h := by
  classical
  refine ⟨fun f => ?_, ⟨parametrization h, params_crt h⟩, ?_⟩
  · rw [card_crt h]
    exact extremal_bound h _
  · exact (Fintype.card_congr (parametrization h).symm).trans (parameter_count q)

omit [NeZero q] in
theorem totient_modulus (h : Nat.Coprime 2 q) : (2*q).totient = q-1 := by
  rw [Nat.totient_mul h, Nat.totient_two, Nat.totient_prime (Fact.out : q.Prime), one_mul]

theorem realizes_iff (h : Nat.Coprime 2 q) (f : Equiv.Perm (R q)) (p : P q) :
    (∀ x, ZMod.chineseRemainder h (f x) = model p (ZMod.chineseRemainder h x)) ↔
      f = (parametrization h p).val := by
  constructor
  · intro hs
    apply Equiv.ext
    intro x
    exact (ZMod.chineseRemainder h).injective ((hs x).trans (params_crt h p x).symm)
  · rintro rfl
    exact params_crt h p

theorem extremal_iff_unique (h : Nat.Coprime 2 q) (f : Equiv.Perm (R q)) :
    (goodSet f).card = (2*q).totient ↔
      ∃! p : P q, ∀ x, ZMod.chineseRemainder h (f x) = model p (ZMod.chineseRemainder h x) := by
  rw [totient_modulus h]
  constructor
  · intro he
    let z : Ext q := ⟨f,he⟩
    obtain ⟨p,hp⟩ := (parametrization h).surjective z
    have hv : f = (parametrization h p).val := (congrArg Subtype.val hp).symm
    refine ⟨p,(realizes_iff h f p).mpr hv, fun p' hp' => ?_⟩
    apply (parametrization h).injective
    exact Subtype.ext (((realizes_iff h f p').mp hp').symm.trans hv)
  · rintro ⟨p,hp,_⟩
    rw [(realizes_iff h f p).mp hp]
    exact (parametrization h p).property

theorem source_count (h : Nat.Coprime 2 q) :
    Nat.card {f : Equiv.Perm (R q) // (goodSet f).card = (2*q).totient} =
      2^q * q^2 * (q-1) := by
  classical
  rw [totient_modulus h]
  change Nat.card (Ext q) = _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (parametrization h).symm).trans (parameter_count q)

/-- The full classification, exact slope sets, and labeled count in the original ring. -/
theorem odd_prime_theorem (r : ℕ) (hr : r.Prime) (ho : Odd r) :
    letI : Fact r.Prime := ⟨hr⟩
    let C := ZMod.chineseRemainder (Nat.coprime_two_left.mpr ho)
    (∀ f : Equiv.Perm (R r), (goodSet f).card ≤ (2*r).totient) ∧
    (∀ f : Equiv.Perm (R r), (goodSet f).card = (2*r).totient ↔
      ∃! p : P r, ∀ x, C (f x) = model p (C x)) ∧
    (∀ (f : Equiv.Perm (R r)) (p : P r), (∀ x, C (f x) = model p (C x)) →
      ∀ m, m ∈ goodSet f ↔ (C m).1 = 0 ∧ (C m).2 ≠ -(p.1 : ZMod r)) ∧
    Nat.card {f : Equiv.Perm (R r) // (goodSet f).card = (2*r).totient} =
      2^r * r^2 * (r-1) := by
  letI : Fact r.Prime := ⟨hr⟩
  have h : Nat.Coprime 2 r := Nat.coprime_two_left.mpr ho
  refine ⟨fun f => ?_, extremal_iff_unique h, fun f p hf m => ?_, source_count h⟩
  · rw [totient_modulus h, card_crt h]
    exact extremal_bound h _
  · rw [(realizes_iff h f p).mp hf]
    exact params_good h p m

end GoodSlopes787

#print axioms GoodSlopes787.odd_prime_theorem
#print axioms GoodSlopes787.complete
#print axioms GoodSlopes787.extremal_iff_unique
#print axioms GoodSlopes787.params_good
#print axioms GoodSlopes787.source_count
