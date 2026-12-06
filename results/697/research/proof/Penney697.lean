import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Penney697
abbrev Word := List Bool
def v : Word := [true, false, false, false]
def w : Word := [false, true, true, false]

def Wins (u x : Word) : Prop :=
  u <:+ x ∧ ∀ k : Fin x.length, ¬ (v <:+: x.take k.val) ∧ ¬ (w <:+: x.take k.val)

def Part (u : Word) (P : Set (Finset Word)) : Prop :=
  (∀ A ∈ P, A.Nonempty ∧ ∀ x ∈ A, Wins u x) ∧
  ∀ x, Wins u x → ∃! A, A ∈ P ∧ x ∈ A

def weight (p : ℝ) (x : Word) : ℝ :=
  p ^ x.count true * (1-p) ^ x.count false
def mass (p : ℝ) (A : Finset Word) : ℝ := A.sum (weight p)

private theorem upper {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {y : Word} (hy : w <:+ y) : weight (1-p) y ≤ p^2 := by
  obtain ⟨t, rfl⟩ := hy
  have hz : 2 ≤ (t ++ w).count false := by
    rw [List.count_append]
    change 2 ≤ t.count false + 2
    omega
  unfold weight
  rw [sub_sub_cancel]
  calc
    _ ≤ (1 : ℝ) * p^2 := mul_le_mul
      (pow_le_one₀ (sub_nonneg.mpr h1) (by linarith))
      (pow_le_pow_of_le_one h0 h1 hz) (pow_nonneg h0 _) zero_le_one
    _ = _ := one_mul _

theorem noPair (A B : Finset Word) (ha : v ∈ A) (hb : ∀ y ∈ B, w <:+ y) :
    ¬ ∀ p : ℝ, 0 < p → p < 1 → mass p A = mass (1-p) B := by
  intro h
  let m : ℝ := B.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hd : 0 < 16 * (m+1) := by linarith
  let p : ℝ := 1 / (16 * (m+1))
  have hp : 0 < p := one_div_pos.mpr hd
  have hpHalf : p ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have h1 : p ≤ 1 := by linarith
  have low : weight p v ≤ mass p A := Finset.single_le_sum
    (f := weight p) (fun x _ => mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr h1) _)) ha
  change p^1 * (1-p)^3 ≤ mass p A at low
  rw [pow_one] at low
  have high : mass (1-p) B ≤ m*p^2 := calc
    _ ≤ ∑ _y ∈ B, p^2 := Finset.sum_le_sum (fun y hy => upper hp.le h1 (hb y hy))
    _ = _ := by simp [m]
  have same := h p hp (by linarith)
  have cube := pow_le_pow_left₀ (a := (1:ℝ)/2) (by norm_num)
    (b := 1-p) (by linarith) 3
  have bound := (mul_le_mul_of_nonneg_left cube hp.le).trans (low.trans (same.le.trans high))
  have identity : p * (16*(m+1)) = 1 := div_mul_cancel₀ _ hd.ne'
  have gap : m*p < (1/2:ℝ)^3 := by nlinarith only [identity, hp]
  have strict := mul_lt_mul_of_pos_left gap hp
  nlinarith only [strict, bound]

theorem noMatchedPartitions :
    ¬ ∃ P Q : Set (Finset Word), Part v P ∧ Part w Q ∧
      ∃ f : P ≃ Q, ∀ (A : P) (p : ℝ), 0 < p → p < 1 →
        mass p A.val = mass (1-p) (f A).val := by
  rintro ⟨P, Q, hP, hQ, f, hf⟩
  obtain ⟨A, hA, _⟩ := hP.2 v (by unfold Wins v w; decide)
  let a : P := ⟨A, hA.1⟩
  exact noPair A (f a).val hA.2 (fun y hy => ((hQ.1 _ (f a).property).2 y hy).1) (hf a)

#print axioms noMatchedPartitions
end Penney697
