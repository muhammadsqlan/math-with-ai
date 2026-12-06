import Mathlib.Data.List.Infix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Parity index of binary words avoiding a single contiguous factor

Ilić, Klavžar and Rho, E-JC 19(3), P44 (2012), Conjecture 5.
Earlier classification: Squire, E-JC 3(1), R17 (1996), equation (9),
Theorems 3.1 and 3.2 and Section 3.1. This file gives an independent proof.

The main declarations are `bounded_signed_language`, `conjecture5`,
`signed_denominator_identity`, `exponential_subsequence` and
`three_run_cutoff_counterexample`. Words are lists of bits. The two counts in
the bounded theorem filter the full enumeration by occurrence and ordinary
integer parity. The power is flattened list replication.

Lean 4.19.0 with mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b.
-/

namespace Parity898
open List Polynomial
open scoped BigOperators ComplexConjugate

abbrev Word := List Bool

/- Signed enumeration and prefix languages. -/
def bit (b : Bool) : ℤ := if b then -1 else 1
def sign (u : Word) : ℤ := (-1 : ℤ) ^ u.count true

@[simp] theorem sign_nil : sign [] = 1 := rfl
@[simp] theorem sign_cons (b : Bool) (u : Word) : sign (b :: u) = bit b * sign u := by
  cases b <;> simp [sign, bit, List.count_cons, pow_succ]

theorem sign_unit (u : Word) : sign u = 1 ∨ sign u = -1 := by
  induction u with
  | nil => exact Or.inl rfl
  | cons b u ih => rcases ih with h | h <;> cases b <;> simp [bit, h]

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def mass (g : Word → ℤ) : ℕ → ℤ
  | 0 => g []
  | n+1 => mass (fun w => g (false :: w)) n - mass (fun w => g (true :: w)) n

theorem enumeration (n : ℕ) (g : Word → ℤ) :
    mass g n = ((words n).map (fun w => sign w * g w)).sum := by
  induction n generalizing g with
  | zero => simp [words, mass]
  | succ n ih =>
    simp only [words, mass, ih, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, sign_cons, bit, Bool.false_eq_true, ite_false, ite_true,
      one_mul, neg_one_mul, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    induction words n with
    | nil => simp
    | cons w l h => simp [h, neg_add, add_comm]

def part (f q w : Word) : ℤ := if q <+: w ∧ ¬ f <:+: w then 1 else 0
def firstHit (f : Word) : Word → ℤ
  | [] => 0
  | b :: w => if f <+: b :: w ∧ ¬ f <:+: w then 1 else 0

def prepend (b : Bool) (g : Word → ℤ) : Word → ℤ
  | [] => 0
  | c :: w => if b = c then g w else 0

def emptyWord (w : Word) : ℤ := if w = [] then 1 else 0

def parityIndex (f : Word) (n : ℕ) : ℤ := mass (part f []) n

theorem mass_zero (n : ℕ) : mass (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mass, ih]

theorem mass_add (n : ℕ) (g h : Word → ℤ) :
    mass (fun w => g w + h w) n = mass g n + mass h n := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih => simp only [mass, ih]; ring

theorem mass_prepend (b : Bool) (g : Word → ℤ) (n : ℕ) :
    mass (prepend b g) (n+1) = bit b * mass g n := by
  cases b <;> simp [mass, prepend, bit, mass_zero]

theorem zero_or_extension (f : Word) (hf : f ≠ []) :
    (fun w => part f [] w + firstHit f w) =
      fun w => emptyWord w + (prepend false (part f []) w + prepend true (part f []) w) := by
  funext w
  cases w with
  | nil => simp [part, firstHit, emptyWord, prepend, hf]
  | cons b w =>
    cases b <;> simp [part, firstHit, emptyWord, prepend, List.infix_cons_iff] <;> split_ifs <;> simp_all

theorem prefix_extension (f q : Word) (b : Bool) (hl : (b :: q).length ≤ f.length) :
    (fun w => part f (b :: q) w + (if b :: q <+: f then firstHit f w else 0)) =
      prepend b (part f q) := by
  funext w
  cases w with
  | nil => simp [part, firstHit, prepend]
  | cons c w =>
    have key (hf : f <+: c :: w) : (b :: q <+: f) ↔ b = c ∧ q <+: w := by
      rw [← List.cons_prefix_cons]
      exact ⟨fun h => h.trans hf, fun h => List.prefix_of_prefix_length_le h hf hl⟩
    by_cases hf : f <+: c :: w
    · simp [part, firstHit, prepend, List.infix_cons_iff, hf, key hf, List.cons_prefix_cons]
      split_ifs <;> simp_all
    · simp [part, firstHit, prepend, List.infix_cons_iff, hf, List.cons_prefix_cons]
      split_ifs <;> simp_all

/- A first hit is at the left end. Thus the overlap recursion prepends a bit. -/
noncomputable def delta (f : Word) : Word → ℂ[X]
  | [] => 1
  | b :: q => C (if b :: q <+: f then 1 else 0) + C (bit b : ℂ) * (X * delta f q)

def Series (g : Word → ℤ) (z v : ℂ) : Prop :=
  HasSum (fun n => (mass g n : ℂ) * z^n) v

theorem empty_mass (n : ℕ) : mass emptyWord n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [mass, emptyWord, mass_zero]

theorem extension_mass (f : Word) (hf : f ≠ []) (n : ℕ) :
    mass (part f []) n + mass (firstHit f) n = mass emptyWord n := by
  have h := congrArg (fun g => mass g n) (zero_or_extension f hf)
  simp only [mass_add] at h
  cases n with
  | zero => simpa [mass, prepend] using h
  | succ n => simpa [mass_prepend, bit] using h

theorem prefix_mass (f q : Word) (b : Bool) (hl : (b :: q).length ≤ f.length) (n : ℕ) :
    mass (part f (b :: q)) n = mass (prepend b (part f q)) n -
      (if b :: q <+: f then mass (firstHit f) n else 0) := by
  have h := congrArg (fun g => mass g n) (prefix_extension f q b hl)
  by_cases hc : b :: q <+: f <;> simpa [hc, mass_add, mass_zero, eq_sub_iff_add_eq] using h

theorem series_prepend {g : Word → ℤ} {z v : ℂ} (b : Bool) (h : Series g z v) :
    Series (prepend b g) z ((bit b : ℂ) * z * v) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, show mass (prepend b g) 0 = 0 from rfl, Int.cast_zero, zero_mul, sub_zero]
  apply (h.mul_left ((bit b : ℂ) * z)).congr_fun
  intro n
  rw [mass_prepend, Int.cast_mul, pow_succ]
  ring

theorem series_empty (z : ℂ) : Series emptyWord z 1 := by
  apply (hasSum_ite_eq 0 (1 : ℂ)).congr_fun
  intro n
  by_cases h : n = 0 <;> simp [empty_mass, h]

theorem overlap (f q : Word) (hl : q.length ≤ f.length) (hf : f ≠ [])
    {z B : ℂ} (hb : Series (firstHit f) z B) :
    Series (part f q) z ((sign q : ℂ) * z^q.length - (delta f q).eval z * B) := by
  induction q with
  | nil =>
    simp only [sign_nil, Int.cast_one, List.length_nil, pow_zero, mul_one, delta, eval_one, one_mul]
    apply ((series_empty z).sub hb).congr_fun
    intro n
    have h := extension_mass f hf n
    rw [← h, Int.cast_add]
    ring
  | cons b q ih =>
    have hs := series_prepend b (ih (by simpa using (Nat.le_trans (Nat.le_succ q.length) hl)))
    by_cases h : b :: q <+: f
    · have ht := hs.sub hb
      convert ht.congr_fun (g := fun n => (mass (part f (b :: q)) n : ℂ) * z^n) (by
        intro n
        dsimp only
        rw [prefix_mass f q b hl, if_pos h, Int.cast_sub]
        ring) using 1
      simp [delta, h, sign_cons, pow_succ]
      ring
    · convert hs.congr_fun (g := fun n => (mass (part f (b :: q)) n : ℂ) * z^n) (by
        intro n
        dsimp only
        rw [prefix_mass f q b hl, if_neg h, sub_zero]) using 1
      simp [delta, h, sign_cons, pow_succ]
      ring

theorem overlap_identity (f : Word) (hf : f ≠ []) {z B : ℂ} (hb : Series (firstHit f) z B) :
    (delta f f).eval z * B = (sign f : ℂ) * z^f.length := by
  have h := overlap f f le_rfl hf hb
  have e : part f f = fun _ => 0 := by
    funext w
    by_cases hp : f <+: w
    · simp [part, hp, hp.isInfix]
    · simp [part, hp]
  rw [e] at h
  have zeroSum : Series (fun _ => 0) z 0 := by simpa [Series, mass_zero] using
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  exact (sub_eq_zero.mp (h.unique zeroSum)).symm

theorem no_inner_root (f : Word) (hf : f ≠ []) (K : ℕ)
    (hk : ∀ n, 0 < n → (parityIndex f n).natAbs ≤ K)
    (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) : (delta f f).eval z ≠ 0 := by
  have hbnd (n : ℕ) : ‖(mass (firstHit f) n : ℂ)‖ ≤ (K : ℝ) := by
    cases n with
    | zero => simp [mass, firstHit]
    | succ n =>
      have h := extension_mass f hf (n+1)
      simp only [empty_mass, Nat.add_one_ne_zero, if_false] at h
      have e : mass (firstHit f) (n+1) = -parityIndex f (n+1) := by unfold parityIndex; omega
      rw [e, Int.cast_neg, norm_neg, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hk (n+1) (by omega)
  have summ : Summable (fun n => (mass (firstHit f) n : ℂ) * z^n) :=
    Summable.of_norm_bounded (fun n => (K:ℝ) * ‖z‖^n)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (K : ℝ)) (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hbnd n) (by positivity))
  have e := overlap_identity f hf summ.hasSum
  intro hd
  rw [hd, zero_mul] at e
  have sn : (sign f : ℂ) ≠ 0 := by rcases sign_unit f with h | h <;> simp [h]
  exact mul_ne_zero sn (pow_ne_zero _ hz0) e.symm

/- Polynomial factorization keeps repeated complex roots with their multiplicities. -/
theorem delta_coeff (f q : Word) (j : ℕ) :
    (delta f q).coeff j =
      if j ≤ q.length ∧ q.drop j <+: f then (sign (q.take j) : ℂ) else 0 := by
  induction q generalizing j with
  | nil => cases j <;> simp [delta, coeff_one]
  | cons b q ih =>
    cases j with
    | zero => by_cases h : b :: q <+: f <;> simp [delta, coeff_C_mul, coeff_X_mul_zero, h]
    | succ j =>
      simp only [delta, coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X_mul,
        List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons, List.take_succ_cons,
        sign_cons, Int.cast_mul, ih]
      split_ifs <;> simp

theorem delta_degree (f : Word) : (delta f f).natDegree = f.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [delta_coeff, not_le.mpr hj]
  · rcases sign_unit f with h | h <;> simp [delta_coeff, h]

theorem delta_real (f q : Word) : (delta f q).map (conj : ℂ →+* ℂ) = delta f q := by
  ext j
  rw [coeff_map, delta_coeff]
  split_ifs <;> simp

noncomputable def factors (s : Multiset ℂ) : ℂ[X] := (s.map (fun a => X - C a)).prod

theorem factors_norm (s : Multiset ℂ) (h : ∀ a ∈ s, 1 ≤ ‖a‖) :
    1 ≤ ‖(factors s).eval 0‖ ∧ ∀ a ∈ s, ‖a‖ ≤ ‖(factors s).eval 0‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [factors, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X,
      eval_C, zero_sub, norm_mul, norm_neg]
    change 1 ≤ ‖a‖ * ‖(factors s).eval 0‖ ∧ _
    constructor
    · exact one_le_mul_of_one_le_of_one_le ha hs.1
    · intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact le_mul_of_one_le_right (norm_nonneg _) hs.1
      · exact (hs.2 b hb).trans (le_mul_of_one_le_left (norm_nonneg _) ha)

theorem linear_reverse (a : ℂ) (h : ‖a‖ = 1) :
    (X - C a).reverse = C (-a) * (X - C (conj a)) := by
  have e : a * conj a = 1 := by simp [Complex.mul_conj', h]
  have q : (X : ℂ[X]).reverse = 1 := by
    simpa only [one_mul, show (1 : ℂ[X]).reverse = 1 by simpa using (reverse_C (1:ℂ))] using (reverse_mul_X (1 : ℂ[X]))
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, q, natDegree_X, pow_one, mul_sub,
    ← C_mul, neg_mul, e]
  simp [add_comm]

theorem factors_reverse (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ (factors s).reverse = C c * (factors s).map (conj : ℂ →+* ℂ) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [factors, show (1 : ℂ[X]).reverse = 1 by simpa using (reverse_C (1:ℂ))]⟩
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    obtain ⟨c, hc, e⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    refine ⟨-a * c, mul_ne_zero (neg_ne_zero.mpr (fun hz => by simp [hz] at ha)) hc, ?_⟩
    have consfac : factors (a ::ₘ s) = (X - C a) * factors s := by simp [factors]
    rw [consfac]
    rw [reverse_mul_of_domain, linear_reverse a ha, e]
    simp only [factors, Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
      Polynomial.map_sub, map_X, map_C, C_mul]
    ring

theorem reciprocal_of_no_inner_root (f : Word)
    (inner : ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → (delta f f).eval z ≠ 0) :
    (delta f f).reverse = C (sign f : ℂ) * delta f f := by
  let P := delta f f
  have hc : P.coeff 0 = 1 := by simp [P, delta_coeff]
  have hn : P ≠ 0 := fun h => by simp [h] at hc
  have hl : P.leadingCoeff = (sign f : ℂ) := by
    change (delta f f).leadingCoeff = _
    rw [← coeff_natDegree, delta_degree]; simp [delta_coeff]
  have hu : ‖P.leadingCoeff‖ = 1 := by rcases sign_unit f with h | h <;> simp [hl, h]
  have eqp : C P.leadingCoeff * factors P.roots = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp (IsAlgClosed.splits P))
  have ev : P.eval 0 = 1 := by rwa [← coeff_zero_eq_eval_zero]
  have evp := congrArg (fun p : ℂ[X] => ‖p.eval 0‖) eqp
  simp only [eval_mul, eval_C, norm_mul, hu, one_mul, ev, norm_one] at evp
  have low (a : ℂ) (ha : a ∈ P.roots) : 1 ≤ ‖a‖ := by
    have hr := (mem_roots hn).mp ha
    change P.eval a = 0 at hr
    apply le_of_not_gt
    intro h
    exact inner a h (fun e => by simp [e, ev] at hr) hr
  have unit := (factors_norm P.roots low).2
  obtain ⟨c, cne, rev⟩ := factors_reverse P.roots (fun a ha => le_antisymm
    ((unit a ha).trans evp.le) (low a ha))
  have hreal : conj P.leadingCoeff = P.leadingCoeff := by rw [hl, map_intCast]
  have big : P.reverse = C c * P := by
    calc
      P.reverse = (C P.leadingCoeff * factors P.roots).reverse := congrArg _ eqp.symm
      _ = C c * (C P.leadingCoeff * factors P.roots).map (conj : ℂ →+* ℂ) := by
        rw [reverse_mul_of_domain, reverse_C, rev, Polynomial.map_mul, map_C, hreal]
        ring
      _ = C c * P := by rw [eqp, show P.map (conj : ℂ →+* ℂ) = P from delta_real _ _]
  have scalar := congrArg (fun p : ℂ[X] => p.coeff 0) big
  simp only [coeff_zero_reverse, coeff_C_mul, hc, mul_one, hl] at scalar
  exact scalar ▸ big

theorem reciprocal (f : Word) (hf : f ≠ []) (K : ℕ)
    (hk : ∀ n, 0 < n → (parityIndex f n).natAbs ≤ K) :
    (delta f f).reverse = C (sign f : ℂ) * delta f f :=
  reciprocal_of_no_inner_root f (no_inner_root f hf K hk)

/- Period support, reflection and unbordered roots. -/
def Period (f : Word) (p : ℕ) : Prop := f.drop p <+: f

theorem support_eq_period (f : Word) (j : ℕ) (hj : j ≤ f.length) :
    (delta f f).coeff j ≠ 0 ↔ Period f j := by
  by_cases h : f.drop j <+: f
  · rcases sign_unit (f.take j) with e | e <;> simp [delta_coeff, Period, hj, h, e]
  · simp [delta_coeff, Period, hj, h]

theorem reflected_of_reciprocal (f : Word) (rev : (delta f f).reverse = C (sign f : ℂ) * delta f f)
    (j : ℕ) (hj : j ≤ f.length)
    (hp : Period f j) : Period f (f.length - j) := by
  have e := congrArg (fun p : ℂ[X] => p.coeff j) rev
  simp only [coeff_reverse, delta_degree, revAt_le hj, coeff_C_mul] at e
  apply (support_eq_period _ _ (Nat.sub_le _ _)).mp
  rw [e]
  apply mul_ne_zero _ ((support_eq_period _ _ hj).mpr hp)
  rcases sign_unit f with h | h <;> simp [h]

theorem period_multiples {f : Word} {p : ℕ} (hp : Period f p) (k : ℕ) : Period f (k*p) := by
  induction k with
  | zero => simp [Period]
  | succ k ih =>
    have h := (List.IsPrefix.drop ih p).trans hp
    simpa [Period, Nat.succ_mul, List.drop_drop] using h

def power (u : Word) (k : ℕ) : Word := (List.replicate k u).flatten
def Unbordered (u : Word) : Prop :=
  u ≠ [] ∧ ∀ v, v <+: u → v <:+ u → v ≠ [] → v = u

theorem tile (u : Word) (k : ℕ) (w : Word) (he : w.length = k * u.length)
    (hp : Period w u.length) (hs : k ≠ 0 → u <+: w) : w = power u k := by
  induction k generalizing w with
  | zero => simp_all [power]
  | succ k ih =>
    have hu := hs (Nat.succ_ne_zero k)
    have he' : (w.drop u.length).length = k * u.length := by
      rw [List.length_drop, he, Nat.succ_mul, Nat.add_sub_cancel]
    have hp' : Period (w.drop u.length) u.length := List.IsPrefix.drop hp _
    have hs' (hk : k ≠ 0) : u <+: w.drop u.length := by
      apply List.prefix_of_prefix_length_le hu hp
      rw [he']
      simpa using (Nat.mul_le_mul_right u.length (show 1 ≤ k by omega))
    rw [← List.prefix_iff_eq_append.mp hu, ih _ he' hp' hs']
    simp [power, List.replicate_succ]

theorem power_suffix (u : Word) {k : ℕ} (hk : 0 < k) : u <:+ power u k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp [power, List.replicate_succ', List.flatten_append]

theorem unbordered_power_of_reflection (f : Word) (hf : f ≠ [])
    (hs : ∀ j, j ≤ f.length → Period f j → Period f (f.length-j)) :
    ∃ u k, 0 < k ∧ Unbordered u ∧ f = power u k := by
  classical
  have full : Period f f.length := by simp [Period]
  have someP : ∃ p, 0 < p ∧ Period f p := ⟨_, List.length_pos_iff_ne_nil.mpr hf, full⟩
  let p := Nat.find someP
  obtain ⟨pos, per⟩ : 0 < p ∧ Period f p := Nat.find_spec someP
  have minp {j} (hj : 0 < j) (h : Period f j) : p ≤ j := Nat.find_min' someP ⟨hj, h⟩
  have le := minp (List.length_pos_iff_ne_nil.mpr hf) full
  let k := f.length / p
  have div : f.length % p + k * p = f.length := by simpa [k, Nat.mul_comm] using Nat.mod_add_div f.length p
  have remainder : Period f (f.length % p) := by
    have e : f.length - k * p = f.length % p := by omega
    rw [← e]
    exact hs _ (by omega) (period_multiples per k)
  have exactDiv : f.length % p = 0 := by
    have small := Nat.mod_lt f.length pos
    by_contra hn
    have := minp (Nat.pos_of_ne_zero hn) remainder
    omega
  have len : f.length = k*p := by omega
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro ek
    exact hf (List.length_eq_zero_iff.mp (by simpa only [ek, Nat.zero_mul] using len))
  let u := f.take p
  have lu : u.length = p := by simp [u, Nat.min_eq_left le]
  have pre : u <+: f := List.take_prefix p f
  have tiling : f = power u k := tile u k f (by rwa [lu]) (by rwa [lu]) (fun _ => pre)
  refine ⟨u,k,hk,⟨List.length_pos_iff_ne_nil.mp (lu.symm ▸ pos), ?_⟩, tiling⟩
  intro v hvp hvs hne
  have suf : u <:+ f := tiling ▸ power_suffix u hk
  have vp := hvp.trans pre
  have vs := hvs.trans suf
  have border : Period f (f.length - v.length) := by
    simpa only [Period, ← List.suffix_iff_eq_drop.mp vs] using vp
  have refl := hs _ (Nat.sub_le _ _) border
  rw [Nat.sub_sub_self vp.length_le] at refl
  have lower := minp (List.length_pos_iff_ne_nil.mpr hne) refl
  exact hvp.eq_of_length_le (lu ▸ lower)

theorem bounded_converse (f : Word) (hf : f ≠ []) (K : ℕ)
    (hk : ∀ n, 0 < n → (parityIndex f n).natAbs ≤ K) :
    ∃ u k, 0 < k ∧ Unbordered u ∧ f = power u k :=
  unbordered_power_of_reflection f hf (reflected_of_reciprocal f (reciprocal f hf K hk))

/- Identify the enumeration, infix test, signed index and original border predicate. -/
theorem words_mem (n : ℕ) (w : Word) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro w h1 h2
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    simp at h2

def avoids (f w : Word) : Bool :=
  !((List.range (w.length + 1)).any (fun i => f.isPrefixOf (w.drop i)))

theorem avoids_spec (f w : Word) : avoids f w = true ↔ ¬ f <:+: w := by
  have h : ((List.range (w.length + 1)).any (fun i => f.isPrefixOf (w.drop i))) = true ↔ f <:+: w := by
    simp only [List.any_eq_true, List.mem_range, List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨i, _, hi⟩
      exact hi.isInfix.trans (List.drop_suffix i w).isInfix
    · rintro ⟨a,b,rfl⟩
      refine ⟨a.length, by simp; omega, ?_⟩
      simp [List.append_assoc]
  simpa [avoids] using not_congr h

def index (f : Word) (d : ℕ) : ℤ := (((words d).filter (avoids f)).map sign).sum

theorem index_eq (f : Word) (n : ℕ) : index f n = parityIndex f n := by
  unfold index parityIndex
  rw [enumeration]
  induction words n with
  | nil => rfl
  | cons w l ih =>
    by_cases h : f <:+: w
    · have hn : avoids f w = false := Bool.eq_false_iff.mpr (by simpa [avoids_spec] using h)
      simp [hn, part, h, ih]
    · have hy := (avoids_spec f w).mpr h
      simp [hy, part, h, ih]

def evenCount (f : Word) (n : ℕ) : ℕ :=
  (((words n).filter (avoids f)).filter (fun w => decide (Even (w.count true)))).length
def oddCount (f : Word) (n : ℕ) : ℕ :=
  (((words n).filter (avoids f)).filter (fun w => decide (Odd (w.count true)))).length

theorem count_difference (f : Word) (n : ℕ) :
    index f n = (evenCount f n : ℤ) - (oddCount f n : ℤ) := by
  unfold index evenCount oddCount
  induction (words n).filter (avoids f) with
  | nil => simp
  | cons w l ih =>
    rcases Nat.even_or_odd (w.count true) with he | ho
    · have ho := Nat.not_odd_iff_even.mpr he
      simp [he, ho, sign, he.neg_one_pow, ih]
      omega
    · have he := Nat.not_even_iff_odd.mpr ho
      simp [he, ho, sign, ho.neg_one_pow, ih]
      omega

def NoProperBorder (u : Word) : Prop := u ≠ [] ∧ ∀ b : ℕ, 0 < b → b < u.length →
  u.take b ≠ u.drop (u.length - b)

theorem border_lengths {u : Word} (h : Unbordered u) : NoProperBorder u := by
  refine ⟨h.1, ?_⟩
  intro b hb hbu e
  have hn : u.take b ≠ [] := List.length_pos_iff_ne_nil.mp (by simpa [Nat.min_eq_left hbu.le] using hb)
  have hs : u.take b <:+ u := e ▸ List.drop_suffix _ _
  have lens := congrArg List.length (h.2 _ (List.take_prefix _ _) hs hn)
  simp only [List.length_take, Nat.min_eq_left hbu.le] at lens
  omega

theorem bounded_signed_language (f : Word) (hf : f ≠ []) (K : ℕ)
    (h : ∀ d : ℕ, 0 < d → ((evenCount f d : ℤ) - (oddCount f d : ℤ)).natAbs ≤ K) :
    ∃ u k, 0 < k ∧ NoProperBorder u ∧ f = power u k := by
  obtain ⟨u,k,hk,hu,he⟩ := bounded_converse f hf K (fun d hd => by
    rw [← index_eq, count_difference]; exact h d hd)
  exact ⟨u,k,hk,border_lengths hu,he⟩

def Claim : Prop := ∀ f : Word, f ≠ [] →
  (∀ d : ℕ, 0 < d → (index f d).natAbs ≤ 1) →
  ∃ u k, 0 < k ∧ NoProperBorder u ∧ f = power u k

theorem conjecture5 : Claim := by
  intro f hf h
  apply bounded_signed_language f hf 1
  intro d hd
  rw [← count_difference]
  exact h d hd

/- The polynomial also gives an unconditional formal identity in each degree. -/
theorem prefix_suffix_sign (f : Word) (j : ℕ) (h : Period f j) :
    sign (f.take j) = sign (f.drop (f.length-j)) := by
  have a := congrArg (fun w : Word => w.count true) (List.take_append_drop j f)
  have b := congrArg (fun w : Word => w.count true) (List.prefix_iff_eq_append.mp h)
  simp only [List.count_append, List.length_drop] at a b
  unfold sign
  congr 1
  omega

theorem suffix_coeff (f : Word) (j : ℕ) : (delta f f).coeff j =
    if j ≤ f.length ∧ f.drop j <+: f then (sign (f.drop (f.length-j)) : ℂ) else 0 := by
  rw [delta_coeff]
  split_ifs with h
  · rw [prefix_suffix_sign f j h.2]
  · rfl

def shift (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => x n

def act (f : Word) : Word → (ℕ → ℤ) → ℕ → ℤ
  | [], x, n => x n
  | b :: q, x, n => (if b :: q <+: f then x n else 0) + bit b * shift (act f q x) n

theorem act_coeff (f q : Word) (x : ℕ → ℤ) (n : ℕ) :
    (act f q x n : ℂ) = ∑ j ∈ Finset.range (n+1), (delta f q).coeff j * (x (n-j) : ℂ) := by
  induction q generalizing n with
  | nil =>
    simp [act, delta, coeff_one, ite_mul, Finset.sum_ite_eq']
  | cons b q ih =>
    cases n with
    | zero =>
      by_cases h : b :: q <+: f <;> simp [act, shift, delta, coeff_C_mul, coeff_X_mul_zero, h]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [delta, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_succ, zero_add,
        coeff_X_mul_zero, mul_zero, add_zero, coeff_C_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      simp only [act, shift, Int.cast_add, Int.cast_mul, ih, Finset.mul_sum]
      by_cases h : b :: q <+: f <;> simp [h, mul_assoc, add_comm]

theorem cylinder_coeff (f q : Word) (hf : f ≠ []) (hl : q.length ≤ f.length) (n : ℕ) :
    mass (part f q) n + act f q (mass (firstHit f)) n =
    if n = q.length then sign q else 0 := by
  induction q generalizing n with
  | nil => simpa [act, empty_mass] using extension_mass f hf n
  | cons b q ih =>
    have lq : q.length ≤ f.length := by simpa using (Nat.le_trans (Nat.le_succ q.length) hl)
    rw [prefix_mass f q b hl]
    cases n with
    | zero =>
      simp only [mass, prepend, act, shift, mul_zero, add_zero, List.length_cons,
        Nat.zero_ne_add_one, if_false]
      ring
    | succ n =>
      simp only [mass_prepend, act, shift, List.length_cons, Nat.succ.injEq, sign_cons]
      have e := congrArg (bit b * ·) (ih lq n)
      by_cases h : n = q.length <;> simp only [h, if_true, if_false] at e ⊢ <;>
        linear_combination e

theorem raw_overlap (f : Word) (hf : f ≠ []) (n : ℕ) :
    act f f (mass (firstHit f)) n = if n = f.length then sign f else 0 := by
  have e : part f f = fun _ => 0 := by
    funext w
    by_cases h : f <+: w <;> simp_all [part, List.IsPrefix.isInfix]
  have h := cylinder_coeff f f hf le_rfl n
  simpa [e, mass_zero] using h

theorem signed_denominator_identity (f : Word) (hf : f ≠ []) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (delta f f).coeff j * (parityIndex f (n-j) : ℂ)) =
      (delta f f).coeff n - (if n = f.length then (sign f : ℂ) else 0) := by
  have h := act_coeff f f (mass (firstHit f)) n
  rw [raw_overlap f hf] at h
  have complement (j : ℕ) : (mass (firstHit f) j : ℂ) =
      (if j = 0 then 1 else 0) - (parityIndex f j : ℂ) := by
    have e := extension_mass f hf j
    rw [empty_mass] at e
    unfold parityIndex
    have ee : mass (firstHit f) j = (if j = 0 then 1 else 0) - mass (part f []) j := by omega
    rw [ee, Int.cast_sub]
    by_cases hj : j = 0 <;> simp [hj]
  simp_rw [complement, mul_sub, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_sub_distrib] at h
  have single : (∑ j ∈ Finset.range (n+1), (if n-j = 0 then (delta f f).coeff j else 0)) =
      (delta f f).coeff n := Finset.sum_eq_single n (fun j hj hn => by
        have hl := Finset.mem_range.mp hj
        rw [if_neg (by omega)]) (fun hn => False.elim (hn (by simp))) |>.trans (by simp)
  rw [single] at h
  by_cases he : n = f.length <;> simp only [he, if_true, if_false, Int.cast_zero] at h ⊢ <;>
    linear_combination h

/- A three-run example contradicts the explicit cutoff in IKR Theorem 4. -/
def sample : Word := [false,true,true,false]
def sampleHit (n : ℕ) : ℤ := mass (firstHit sample) n

theorem sample_recurrence (n : ℕ) : sampleHit (n+4) + sampleHit (n+1) + sampleHit n =
    if n = 0 then 1 else 0 := by
  have e := raw_overlap sample (by decide) (n+4)
  change act sample sample sampleHit (n+4) = _ at e
  simpa [sample, act, shift, bit, sign, List.cons_prefix_cons, add_assoc] using e

def sampleModel : ℕ → ℤ
  | 0 | 1 | 2 | 3 => 0
  | n+4 => (if n = 0 then 1 else 0) - sampleModel (n+1) - sampleModel n

theorem sample_model : ∀ n, sampleHit n = sampleModel n
  | 0 | 1 | 2 | 3 => by decide
  | n+4 => by
    rw [sampleModel, ← sample_model (n+1), ← sample_model n]
    have h := sample_recurrence n
    omega

theorem three_run_cutoff_counterexample : index sample 16 = 0 := by
  have e := extension_mass sample (by decide) 16
  have z : sampleHit 16 = 0 := (sample_model 16).trans (by decide)
  rw [index_eq]
  change parityIndex sample 16 + sampleHit 16 = _ at e
  simpa [z, empty_mass] using e

/- An exponentially large subsequence for every word outside the classified family. -/
theorem exponential_subsequence (f : Word) (hf : f ≠ [])
    (outside : ¬ ∃ u k, 0 < k ∧ NoProperBorder u ∧ f = power u k) :
    ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ, ∃ n ≥ N, r^n < |(index f n : ℝ)| := by
  classical
  by_contra! he
  apply outside
  suffices rev : (delta f f).reverse = C (sign f : ℂ) * delta f f by
    obtain ⟨u,k,hk,hu,hp⟩ := unbordered_power_of_reflection f hf (reflected_of_reciprocal f rev)
    exact ⟨u,k,hk,border_lengths hu,hp⟩
  apply reciprocal_of_no_inner_root
  intro z hz hn
  let r : ℝ := 2 / (1 + ‖z‖)
  have den : 0 < 1 + ‖z‖ := by positivity
  have rpos : 1 < r := (one_lt_div den).mpr (by linarith)
  have rt : r * ‖z‖ < 1 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_one den]
    linarith
  obtain ⟨N, hN⟩ := he r rpos
  have summ : Summable (fun n => (mass (firstHit f) n : ℂ) * z^n) := by
    apply Summable.of_norm_bounded_eventually (fun n => (r * ‖z‖)^n)
      (summable_geometric_of_lt_one (mul_nonneg (by linarith) (norm_nonneg _)) rt)
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨max N 1, fun n h => ?_⟩
    have hn0 : n ≠ 0 := by omega
    have eq := extension_mass f hf n
    rw [empty_mass, if_neg hn0] at eq
    have e : mass (firstHit f) n = -index f n := by rw [index_eq]; unfold parityIndex; omega
    rw [e, Int.cast_neg, norm_mul, norm_neg, Complex.norm_intCast, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hN n (by omega)) (by positivity)
  intro root
  have eq := overlap_identity f hf summ.hasSum
  rw [root, zero_mul] at eq
  have sn : (sign f : ℂ) ≠ 0 := by rcases sign_unit f with h | h <;> simp [h]
  exact mul_ne_zero sn (pow_ne_zero _ hn) eq.symm

#print axioms signed_denominator_identity
#print axioms reciprocal
#print axioms bounded_signed_language
#print axioms conjecture5
#print axioms exponential_subsequence
#print axioms three_run_cutoff_counterexample

end Parity898
