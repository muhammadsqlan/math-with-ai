import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Fixed-degree fringe-subtree covariances
Lean 4.19.0, mathlib v4.19.0.

`kernel_eq_BHJ` gives equations (1.8)-(1.10) of Berzunza Ojeda,
Holmgren and Janson, using proper occurrences to correct the diagonal.
`positive_from_covariance` proves strict positivity once each augmented
two-variable covariance form is positive semidefinite. Theorem 1.5 of
the paper supplies the limiting kernel and this semidefiniteness.
-/
namespace Fringe
inductive Tree (A : ℕ → Prop) where
  | node (d : ℕ) (ok : A d) (kids : Fin d → Tree A)
namespace Tree
variable {A : ℕ → Prop}
def sz : Tree A → ℕ
  | .node _ _ kids => 1 + ∑ i, sz (kids i)
def deg : Tree A → ℕ
  | .node d _ _ => d
def tally (w : Tree A → ℝ) : Tree A → ℝ
  | t@(.node _ _ kids) => w t + ∑ i, tally w (kids i)
def leaf (h₀ : A 0) : Tree A := .node 0 h₀ Fin.elim0
/-- A fixed large child and a variable child at the same branching root. -/
def padded {k} (hk : A (k+2)) (L t : Tree A) : Tree A :=
  .node (k+2) hk (Fin.cons L (Fin.cons t (fun _ => L)))

lemma padded_big {k} (hk : A (k+2)) (L t : Tree A) : L.sz < (padded hk L t).sz := by
  simp only [padded, sz, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  omega

lemma arbitrarily_big (h₀ : A 0) {k} (hk : A (k+2)) (M : ℕ) : ∃ L : Tree A, M < L.sz := by
  induction M with
  | zero => exact ⟨leaf h₀, by simp [leaf, sz]⟩
  | succ M ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨padded hk L L, by have := padded_big hk L L; omega⟩

/-- A finitely supported difference of these additive statistics vanishes on all
trees if an allowed root has a spare child slot. Every positive root degree
then has zero toll. -/
theorem branchingRigidity {M k : ℕ} (h₀ : A 0) (hk : A (k+2))
    (f : Tree A → ℝ) (h : ℕ → ℝ)
    (tail : ∀ t : Tree A, M < t.sz →
      f t = 0 ∧ tally (fun u => f u - h u.deg) t = 0) :
    ∀ t : Tree A, 0 < t.deg → f t = 0 := by
  let G := tally (fun u => f u - h u.deg)
  have step (d : ℕ) (hd : A d) (c : Fin d → Tree A) :
      G (.node d hd c) = f (.node d hd c) - h d + ∑ i, G (c i) := rfl
  obtain ⟨L, hL⟩ := arbitrarily_big h₀ hk M
  have large (t : Tree A) := tail (padded hk L t) (Nat.lt_trans hL (padded_big hk L t))
  have slot (t : Tree A) : (0:ℝ) = 0 - h (k+2) +
      (G L + (G t + ∑ _i : Fin k, G L)) := by
    have e := step (k+2) hk (Fin.cons L (Fin.cons t (fun _ => L)))
    change G (padded hk L t) = f (padded hk L t) - _ + _ at e
    rw [show G (padded hk L t) = 0 from (large t).2, (large t).1] at e
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using e
  have gz (t : Tree A) : G t = 0 := by
    have zL : G L = 0 := (tail L hL).2
    linarith only [slot t, slot L, zL]
  have hz (d : ℕ) (hd : A (d+1)) : h (d+1) = 0 := by
    let b : Tree A := .node (d+1) hd (fun _ => L)
    have big : M < b.sz := by
      simp only [b, sz, Fin.sum_univ_succ]
      omega
    have e := step (d+1) hd (fun _ => L)
    change G b = f b - h (d+1) + _ at e
    rw [(tail b big).1] at e
    simpa [gz] using e
  intro t ht
  cases t with
  | node d hd c =>
    cases d with
    | zero => simp [deg] at ht
    | succ d =>
      have e := step (d+1) hd c
      simpa [gz, hz d hd] using e.symm
noncomputable def occ (s : Tree A) : Tree A → ℝ := by
  classical
  exact tally (fun t => if t = s then 1 else 0)

noncomputable def proper (s : Tree A) : Tree A → ℝ
  | .node _ _ c => ∑ i, occ s (c i)

def mass (p : ℕ → ℝ) : Tree A → ℝ
  | .node d _ c => p d * ∏ i, mass p (c i)

lemma mass_ne_zero (p : ℕ → ℝ) (hp : ∀ d, A d → p d ≠ 0) (t : Tree A) : mass p t ≠ 0 := by
  induction t with
  | node d hd c ih =>
    exact mul_ne_zero (hp d hd) (Finset.prod_ne_zero_iff.mpr fun i _ => ih i)

lemma child_lt {d} (hd : A d) (c : Fin d → Tree A) (i : Fin d) :
    (c i).sz < (node d hd c).sz := by
  have e := Finset.single_le_sum (f := fun j => (c j).sz)
    (fun j (_ : j ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ i)
  change (c i).sz ≤ ∑ j, (c j).sz at e
  simp only [sz]
  omega

lemma occ_zero_of_lt (s t : Tree A) (lt : t.sz < s.sz) : occ s t = 0 := by
  classical
  induction t with
  | node d hd c ih =>
    have ne : node d hd c ≠ s := fun e => (Nat.ne_of_lt lt) (congrArg sz e)
    change (if node d hd c = s then (1 : ℝ) else 0) + (∑ i, occ s (c i)) = 0
    rw [if_neg ne, zero_add]
    exact Finset.sum_eq_zero fun i _ => ih i (Nat.lt_trans (child_lt hd c i) lt)

lemma proper_zero {s t : Tree A} (le : t.sz ≤ s.sz) : proper s t = 0 := by
  cases t with
  | node d hd c =>
    exact Finset.sum_eq_zero fun i _ => occ_zero_of_lt _ _ (Nat.lt_of_lt_of_le (child_lt hd c i) le)

lemma occ_self (s : Tree A) : occ s s = 1 := by
  classical
  cases s with
  | node d hd c =>
    let t := node d hd c
    change (if t = t then (1 : ℝ) else 0) + proper t t = 1
    simp [proper_zero]

def unary (h₁ : A 1) (t : Tree A) : Tree A := .node 1 h₁ (fun _ => t)

@[simp] lemma unary_sz (h₁ : A 1) (t : Tree A) : (unary h₁ t).sz = t.sz + 1 := by
  simp [unary, sz, Nat.add_comm]

lemma leaf_of_deg_zero (h₀ : A 0) {t : Tree A} (ht : t.deg = 0) : t = leaf h₀ := by
  cases t with
  | node d hd c =>
    change d = 0 at ht
    subst d
    apply congrArg (node 0 h₀)
    funext i
    exact Fin.elim0 i

lemma unary_of_deg_pos (noFork : ∀ k, ¬ A (k+2)) {t : Tree A} (ht : 0 < t.deg) :
    ∃ (h₁ : A 1) (u : Tree A), t = unary h₁ u := by
  cases t with
  | node d hd c =>
    cases d with
    | zero => simp [deg] at ht
    | succ d =>
      cases d with
      | zero =>
        refine ⟨hd, c 0, ?_⟩
        apply congrArg (node 1 hd)
        funext i
        rw [Fin.eq_zero i]
      | succ k => exact (noFork k hd).elim

def chain (h₀ : A 0) (h₁ : A 1) : ℕ → Tree A
  | 0 => leaf h₀
  | n+1 => unary h₁ (chain h₀ h₁ n)

lemma chain_sz (h₀ : A 0) (h₁ : A 1) (n : ℕ) : (chain h₀ h₁ n).sz = n+1 := by
  induction n with
  | zero => simp [chain, leaf, sz]
  | succ k ih => simp [chain, ih]

lemma eq_chain (h₀ : A 0) (h₁ : A 1) (noFork : ∀ k, ¬ A (k+2)) (t : Tree A) :
    ∃ n, t = chain h₀ h₁ n := by
  induction t with
  | node d hd c ih =>
    cases d with
    | zero => exact ⟨0, leaf_of_deg_zero h₀ rfl⟩
    | succ d =>
      cases d with
      | zero =>
        obtain ⟨n, hn⟩ := ih 0
        refine ⟨n+1, ?_⟩
        apply congrArg (node 1 hd)
        funext i
        simpa only [Fin.eq_zero i] using hn
      | succ k => exact (noFork k hd).elim

lemma size_injective (h₀ : A 0) (h₁ : A 1) (noFork : ∀ k, ¬ A (k+2)) :
    Function.Injective (@sz A) := by
  intro s t e
  obtain ⟨n, rfl⟩ := eq_chain h₀ h₁ noFork s
  obtain ⟨m, rfl⟩ := eq_chain h₀ h₁ noFork t
  simp only [chain_sz, Nat.add_right_cancel_iff] at e
  exact congrArg (chain h₀ h₁) e

/-- A null linear combination gives the displayed row identity against every
test tree. Grafting handles branching supports. For unary supports, test the
largest active path, its extension, and its child. -/
theorem separation {p : ℕ → ℝ} (hp : ∀ d, A d → p d ≠ 0) (hp₁ : p 1 ≠ 1)
    (h₀ : A 0) (Q : Finset (Tree A)) (f : Tree A → ℝ) (h : ℕ → ℝ)
    (support : ∀ t, t ∈ Q ↔ f t ≠ 0) (atLeaf : f (leaf h₀) = 0)
    (row : ∀ s, mass p s * tally (fun u => f u - h u.deg) s +
      ∑ t ∈ Q, f t * mass p t * proper s t = 0) :
    ∀ t, f t = 0 := by
  classical
  intro t
  by_contra ht
  obtain ⟨B, hBQ, hmax⟩ := Finset.exists_max_image Q sz ⟨t, (support t).2 ht⟩
  have hB : f B ≠ 0 := (support B).1 hBQ
  have pos : 0 < B.deg := by
    by_contra! hu
    exact hB ((congrArg f (leaf_of_deg_zero h₀ (by omega))).trans atLeaf)
  let G := tally (fun u => f u - h u.deg)
  have full (s : Tree A) (hs : B.sz ≤ s.sz) : G s = 0 := by
    have ez : (∑ t ∈ Q, f t * mass p t * proper s t) = 0 :=
      Finset.sum_eq_zero fun t hT => by rw [proper_zero (le_trans (hmax t hT) hs), mul_zero]
    have e := row s
    rw [ez, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (mass_ne_zero p hp s)
  have outside (s : Tree A) (hs : B.sz < s.sz) : f s = 0 := by
    by_contra hn
    exact (Nat.not_le_of_lt hs) (hmax s ((support s).2 hn))
  by_cases fork : ∃ k, A (k+2)
  · obtain ⟨k, hk⟩ := fork
    exact hB (branchingRigidity h₀ hk f h
      (fun u hu => ⟨outside u hu, full u (Nat.le_of_lt hu)⟩) B pos)
  · push_neg at fork
    obtain ⟨h₁, u, heq⟩ := unary_of_deg_pos fork pos
    subst B
    have step (v : Tree A) : G (unary h₁ v) = f (unary h₁ v) - h 1 + G v := by
      change f (unary h₁ v) - h 1 + (∑ _i : Fin 1, G v) = _
      rw [Fin.sum_univ_one]
    have top := full (unary h₁ u) le_rfl
    have above : (unary h₁ u).sz < (unary h₁ (unary h₁ u)).sz := by simp
    have zeroOne : h 1 = 0 := by
      linarith only [step (unary h₁ u), top,
        full _ (le_of_lt above), outside _ above]
    have gu : G u = - f (unary h₁ u) := by linarith only [step u, top, zeroOne]
    have prob : mass p (unary h₁ u) = p 1 * mass p u := by simp [mass, unary]
    have last : proper u (unary h₁ u) = 1 := by simp [proper, unary, occ_self]
    have onlyOne : (∑ t ∈ Q, f t * mass p t * proper u t) =
        f (unary h₁ u) * mass p (unary h₁ u) * proper u (unary h₁ u) := by
      apply Finset.sum_eq_single (unary h₁ u)
      · intro v hv hne
        have lt := lt_of_le_of_ne (hmax v hv) (fun e => hne (size_injective h₀ h₁ fork e))
        have le : v.sz ≤ u.sz := by simpa only [unary_sz, Nat.lt_succ_iff] using lt
        rw [proper_zero le, mul_zero]
      · intro habs
        exact (habs hBQ).elim
    have e := row u
    change mass p u * G u + _ = 0 at e
    rw [gu, onlyOne, last, mul_one, prob] at e
    have z : f (unary h₁ u) * mass p u * (p 1 - 1) = 0 := by linarith only [e]
    exact (mul_ne_zero (mul_ne_zero hB (mass_ne_zero p hp u)) (sub_ne_zero.mpr hp₁)) z

noncomputable def mark (t s : Tree A) : ℝ := by
  classical
  exact if s = t then 1 else 0

def degreeCount (t : Tree A) (d : ℕ) : ℝ := tally (fun u => if u.deg = d then 1 else 0) t
noncomputable def correction (p : ℕ → ℝ) (t : Tree A) (d : ℕ) : ℝ :=
  mass p t * (degreeCount t d / p d - (d : ℝ) * ((t.sz - 1 : ℕ) : ℝ))

noncomputable def kernel (p : ℕ → ℝ) (t s : Tree A) : ℝ :=
  mass p s * tally (fun u => mark t u - correction p t u.deg) s + mass p t * proper s t

noncomputable def against (p : ℕ → ℝ) (Q : Finset (Tree A)) (f : Tree A → ℝ) (s : Tree A) : ℝ :=
  ∑ t ∈ Q, f t * kernel p t s

noncomputable def energy (p : ℕ → ℝ) (Q : Finset (Tree A)) (f : Tree A → ℝ) : ℝ :=
  ∑ s ∈ Q, f s * against p Q f s

lemma tally_linear {ι : Type*} (Q : Finset ι) (a : ι → ℝ) (w : ι → Tree A → ℝ) (t : Tree A) :
    tally (fun s => ∑ i ∈ Q, a i * w i s) t = ∑ i ∈ Q, a i * tally (w i) t := by
  induction t with
  | node d hd c ih =>
    simp only [tally, ih, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Q)]

lemma mark_sum (Q : Finset (Tree A)) (f : Tree A → ℝ)
    (support : ∀ t, t ∈ Q ↔ f t ≠ 0) (s : Tree A) :
    ∑ t ∈ Q, f t * mark t s = f s := by
  classical
  by_cases hs : s ∈ Q
  · simp [mark, mul_ite, hs]
  · have hf : f s = 0 := not_ne_iff.mp (fun h => hs ((support s).2 h))
    simp [mark, mul_ite, hs, hf]

lemma against_eq (p : ℕ → ℝ) (Q : Finset (Tree A)) (f : Tree A → ℝ)
    (support : ∀ t, t ∈ Q ↔ f t ≠ 0) (s : Tree A) :
    against p Q f s = mass p s * tally (fun u => f u - ∑ t ∈ Q, f t * correction p t u.deg) s +
      ∑ t ∈ Q, f t * mass p t * proper s t := by
  have fun_eq : (fun u => f u - ∑ t ∈ Q, f t * correction p t u.deg) =
      (fun u => ∑ t ∈ Q, f t * (mark t u - correction p t u.deg)) := by
    funext u
    simp only [mul_sub, Finset.sum_sub_distrib, mark_sum Q f support]
  rw [fun_eq, tally_linear]
  simp only [against, kernel, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
    mul_left_comm]


lemma tally_sub (v w : Tree A → ℝ) (s : Tree A) :
    tally (fun u => v u - w u) s = tally v s - tally w s := by
  induction s with
  | node d hd c ih =>
    simp only [tally, ih, Finset.sum_sub_distrib]
    ring

lemma tally_mul (b : ℝ) (v : Tree A → ℝ) (s : Tree A) :
    tally (fun u => b * v u) s = b * tally v s := by
  induction s with
  | node d hd c ih =>
    simp only [tally, ih, mul_add, Finset.mul_sum]

lemma size_pos (s : Tree A) : 0 < s.sz := by
  cases s with
  | node d hd c => simp [sz]

lemma degree_sum (s : Tree A) :
    tally (fun u : Tree A => (u.deg : ℝ)) s = (s.sz : ℝ) - 1 := by
  induction s with
  | node d hd c ih =>
    simp only [tally, ih]
    simp only [deg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sz, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring

theorem kernel_eq_formula (p : ℕ → ℝ) (t s : Tree A) :
    kernel p t s = mass p s * occ t s + mass p t * proper s t +
      mass p t * mass p s * (((t.sz : ℝ)-1) * ((s.sz : ℝ)-1) -
        tally (fun v => degreeCount t v.deg / p v.deg) s) := by
  let e : ℝ := ((t.sz-1 : ℕ) : ℝ)
  have edge : e = (t.sz : ℝ)-1 := by
    exact Nat.cast_pred (size_pos t)
  have fix : (fun u : Tree A => correction p t u.deg) =
      (fun u => mass p t * (degreeCount t u.deg / p u.deg - e * (u.deg : ℝ))) := by
    funext u
    simp only [correction, e, mul_comm e (u.deg : ℝ)]
  have mk : tally (mark t) s = occ t s := rfl
  unfold kernel
  rw [tally_sub, mk, fix, tally_mul, tally_sub, tally_mul, degree_sum, edge]
  ring

lemma occ_eq_root_plus_proper (s t : Tree A) :
    occ s t = mark s t + proper s t := by
  cases t
  rfl

/-- The semidefiniteness assumption is precisely nonnegativity of the variance
of a linear combination of the statistic indexed by f and one test count. -/
theorem positive_from_covariance {p : ℕ → ℝ} (hp : ∀ d, A d → p d ≠ 0) (hp₁ : p 1 ≠ 1)
    (h₀ : A 0) (Q : Finset (Tree A)) (active : Q.Nonempty) (f : Tree A → ℝ)
    (support : ∀ t, t ∈ Q ↔ f t ≠ 0) (atLeaf : f (leaf h₀) = 0)
    (psd : ∀ (s : Tree A) (x y : ℝ),
      0 ≤ x^2 * energy p Q f + 2*x*y * against p Q f s + y^2 * kernel p s s) :
    0 < energy p Q f := by
  obtain ⟨t, ht⟩ := active
  have nn : 0 ≤ energy p Q f := by simpa using psd t 1 0
  by_contra! nonpos
  have zero := le_antisymm nonpos nn
  have cross (s : Tree A) : against p Q f s = 0 := by
    by_contra nonzero
    have diag : 0 ≤ kernel p s s := by simpa using psd s 0 1
    have pos := mul_pos (show 0 < kernel p s s + 2 by linarith only [diag])
      (sq_pos_of_ne_zero nonzero)
    have e := psd s (-(kernel p s s + 1)) (against p Q f s)
    rw [zero] at e
    nlinarith only [e, pos]
  exact (support t).1 ht (separation hp hp₁ h₀ Q f (fun d => ∑ t ∈ Q, f t * correction p t d)
    support atLeaf (fun s => (against_eq p Q f support s).symm.trans (cross s)) t)

lemma deg_lt_size (s : Tree A) : s.deg < s.sz := by
  cases s with
  | node d hd c =>
    have le : ∑ _i : Fin d, (1:ℕ) ≤ ∑ i : Fin d, (c i).sz :=
      Finset.sum_le_sum fun i _ => size_pos (c i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at le
    change d ≤ ∑ i : Fin d, (c i).sz at le
    simp only [deg, sz]
    omega

lemma tally_congr_small (s : Tree A) (v w : Tree A → ℝ)
    (agree : ∀ t : Tree A, t.sz ≤ s.sz → v t = w t) : tally v s = tally w s := by
  induction s with
  | node d hd c ih =>
    simp only [tally]
    rw [agree _ le_rfl]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih i
      (fun t h => agree t (le_trans h (Nat.le_of_lt (child_lt hd c i))))

lemma tally_by_degree (s : Tree A) (g : ℕ → ℝ) :
    tally (fun v => g v.deg) s = ∑ d ∈ Finset.range s.sz, g d * degreeCount s d := by
  calc
    _ = tally (fun u : Tree A =>
        ∑ d ∈ Finset.range s.sz, g d * (if u.deg = d then (1:ℝ) else 0)) s := by
      apply tally_congr_small
      intro u hu
      have lt := Nat.lt_of_lt_of_le (deg_lt_size u) hu
      simp [mul_ite, lt]
    _ = _ := tally_linear (Finset.range s.sz) g (fun d u => if u.deg = d then 1 else 0) s

theorem kernel_eq_BHJ (p : ℕ → ℝ) (t s : Tree A) :
    kernel p t s = mass p s * occ t s + mass p t * (occ s t - mark s t) +
      mass p t * mass p s * (((t.sz : ℝ)-1) * ((s.sz : ℝ)-1) -
        ∑ d ∈ Finset.range s.sz, (degreeCount t d / p d) * degreeCount s d) := by
  have pr : proper s t = occ s t - mark s t := by linarith only [occ_eq_root_plus_proper s t]
  rw [kernel_eq_formula, pr, tally_by_degree s (fun d => degreeCount t d / p d)]

end Tree
end Fringe

#print axioms Fringe.Tree.kernel_eq_BHJ
#print axioms Fringe.Tree.positive_from_covariance
