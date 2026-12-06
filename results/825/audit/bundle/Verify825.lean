import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Open Math Chat 825
The two final implications use respectively Zhang--Kitaev, Theorem 1 (5),
and Ma, Theorem 4.1. Each literature statement is an explicit hypothesis.
The doubled Eulerian-expression theorem is unconditional. -/

namespace Audit825
open Polynomial
noncomputable section

set_option linter.unusedVariables false in
/-- West's maximum-splitting recursion on a word. -/
def west (l : List ℕ) : List ℕ :=
  match h : l.max? with
  | none => []
  | some m =>
      let i := l.idxOf m
      west (l.take i) ++ west (l.drop (i + 1)) ++ [m]
termination_by l.length
decreasing_by
  all_goals
    have hi := List.idxOf_lt_length (List.max?_eq_some_iff'.mp h).1
    simp only [List.length_take, List.length_drop]
    omega

def descents : List ℕ → ℕ
  | a :: b :: l => (if a > b then 1 else 0) + descents (b :: l)
  | _ => 0

def sortable (n : ℕ) : List (List ℕ) :=
  let idn := List.range' 1 n
  idn.permutations.filter (fun l => (west^[n - 3]) l == idn)

def w (n k : ℕ) : ℕ := (sortable n).countP (fun l => descents l == k)

def enumerator (ls : List (List ℕ)) : ℝ[X] :=
  (ls.map (fun l => (X : ℝ[X]) ^ descents l)).sum

def W (n : ℕ) : ℝ[X] := enumerator (sortable n)

theorem coeff_enumerator (ls : List (List ℕ)) (k : ℕ) :
    (enumerator ls).coeff k = (ls.countP (fun l => descents l == k) : ℕ) := by
  induction ls with
  | nil => simp [enumerator]
  | cons a l ih =>
    change (X ^ descents a + enumerator l).coeff k = _
    rw [coeff_add, coeff_X_pow, ih, List.countP_cons]
    simp only [beq_iff_eq, Nat.cast_add]
    by_cases h : k = descents a
    · rw [if_pos h, if_pos h.symm, Nat.cast_one, add_comm]
    · rw [if_neg h, if_neg (Ne.symm h), Nat.cast_zero, add_zero, zero_add]

theorem coeff_W (n k : ℕ) : (W n).coeff k = (w n k : ℝ) :=
  coeff_enumerator _ _

theorem interiorBound (n k a b c d : ℤ)
    (hn : 8 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ n-3)
    (hb : 0 ≤ b) (hbc : 2*c ≤ b)
    (hA : (2*((k+1)*(n-k))-(n+1))*b ≤ a)
    (hD : 2*d = 5*b+(2*n-3)*c) :
    2*((k+1)*(n-k))*d ≤ n*a := by
  let p := (k+1)*(n-k)
  change (2*p-(n+1))*b ≤ a at hA
  change 2*p*d ≤ n*a
  have hprod := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ n-3-k by omega)
  have hp : 2*(n+1) ≤ p := by dsimp [p]; nlinarith only [hprod, hn]
  have h1 := mul_le_mul_of_nonneg_left hbc (show 0 ≤ 2*n-3 by omega)
  have h2 := mul_nonneg (show 0 ≤ n-7 by omega) hb
  have h3 : 4*d ≤ 3*n*b := by nlinarith only [h1, h2, hD]
  have h4 := mul_le_mul_of_nonneg_right hp hb
  have h5 : 3*p*b ≤ 2*a := by nlinarith only [hA, h4]
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ p by omega)
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ n by omega)
  nlinarith only [h6, h7]

theorem newtonTransfer (n p a d m : ℤ)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 < a)
    (hm : p*m ≤ (p-n)*a^2) (hd : 2*p*d ≤ n*a) : m < (a-d)^2 := by
  have hDa := mul_le_mul_of_nonneg_right hd ha.le
  have hs : p*m < p*(a-d)^2 := by
    by_cases hz : d=0
    · rw [hz, sub_zero]
      have hpos := mul_pos hn (sq_pos_of_pos ha)
      nlinarith only [hm, hpos]
    · have hpos := mul_pos hp (sq_pos_of_ne_zero hz)
      nlinarith only [hm, hDa, hpos]
  exact lt_of_mul_lt_mul_left hs hp.le

def E : Nat → Int → Int
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => (k+1)*E n k + ((n:ℤ)+1-k)*E n (k-1)

def twiceW (n : Nat) (k : ℤ) : ℤ :=
  2*E n k - 5*E (n-2) (k-1) -
    (2*(n:ℤ)-3)*(E (n-3) (k-1)+E (n-3) (k-2))

def smallOK (n : Nat) : Bool :=
  (List.range (n-2)).all fun i =>
    let k : ℤ := (i:ℤ) + 1
    decide (twiceW n (k-1) * twiceW n (k+1) < (twiceW n k)^2)

theorem smallRows : [4,5,6,7].all smallOK = true := by decide

private theorem e_neg (n : ℕ) (k : ℤ) (hk : k < 0) : E n k = 0 := by
  induction n generalizing k with
  | zero => simp [E, ne_of_lt hk]
  | succ n ih => rw [E, ih k hk, ih (k-1) (by omega)]; ring

private theorem e_past (n : ℕ) (k : ℤ) (h : (n : ℤ) < k) : E n k = 0 := by
  induction n generalizing k with
  | zero => simp [E, show k ≠ 0 by omega]
  | succ n ih => rw [E, ih k (by omega), ih (k-1) (by omega)]; ring

private theorem e_top_zero (n : ℕ) (k : ℤ) (hn : 0 < n) (h : (n : ℤ) ≤ k) :
    E n k = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rcases eq_or_lt_of_le h with e | e
    · rw [← e, E, e_past n _ (by omega)]
      simp
    · exact e_past _ _ e

private theorem e_one (n : ℕ) : E n 0 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [E, ih, e_neg n _ (by decide)]; ring

private theorem e_nonneg (n : ℕ) (k : ℤ) : 0 ≤ E n k := by
  induction n generalizing k with
  | zero => unfold E; split <;> decide
  | succ n ih =>
    by_cases lo : k < 0
    · rw [e_neg _ _ lo]
    by_cases hi : (n:ℤ)+1 < k
    · rw [e_past _ _ (by omega)]
    rw [E]
    exact add_nonneg (mul_nonneg (by omega) (ih _)) (mul_nonneg (by omega) (ih _))

private theorem e_pos (n : ℕ) (k : ℤ) (hk : 0 ≤ k) (hnk : k < n) : 0 < E n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hz : k = 0
    · rw [hz, e_one]; decide
    rw [E]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) (e_nonneg _ _))
      (mul_pos (by omega) (ih _ (by omega) (by omega)))

private theorem e_symm (n : ℕ) (k : ℤ) : E (n+1) (n-k) = E (n+1) k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · simp [h]
    · rcases lt_or_gt_of_ne h with h | h
      · rw [e_neg _ k h, e_top_zero 1 _ (by decide) (by omega)]
      · rw [e_neg _ _ (by omega), e_top_zero 1 k (by decide) (by omega)]
  | succ n ih =>
    change ((↑(n+1)-k)+1) * E (n+1) (↑(n+1)-k) + ((n+1:ℕ)+1-(↑(n+1)-k) : ℤ) * E (n+1) (↑(n+1)-k-1) = (k+1)*E (n+1) k + ((n+1:ℕ)+1-k : ℤ)*E (n+1) (k-1)
    push_cast
    rw [show (n:ℤ)+1-k = n-(k-1) by ring, ih (k-1),
        show (n:ℤ)-(k-1)-1 = n-k by ring, ih k]
    ring

private theorem e_symm' (n : ℕ) (hn : 0 < n) (k : ℤ) :
    E n ((n:ℤ)-1-k) = E n k := by
  cases n with
  | zero => omega
  | succ n => simpa using e_symm n k

/-- Multiplying by factorials clears the binomial denominators row by row. -/
private def fac (a : ℤ) : ℤ := a.toNat.factorial
private theorem fac_pos (a : ℤ) : 0 < fac a := by
  unfold fac
  exact_mod_cast Nat.factorial_pos a.toNat
private theorem fac_step (a : ℤ) (ha : 0 < a) : fac a = a * fac (a-1) := by
  unfold fac
  have he : a.toNat = (a-1).toNat + 1 := by omega
  conv_lhs => rw [he, Nat.factorial_succ]
  push_cast
  congr 1; omega

private def F (n : ℕ) (k : ℤ) : ℤ := fac k * fac ((n:ℤ)-1-k) * E n k
private def wt (n : ℕ) (k : ℤ) : ℤ := max (k+1) 0 * max ((n:ℤ)-k) 0
private def LC (f : ℤ → ℤ) : Prop :=
  ∀ i j : ℤ, i ≤ j → f (i-1) * f (j+1) ≤ f i * f j

private theorem lc_product {f g : ℤ → ℤ} (hf : LC f) (hg : LC g)
    (fnn : ∀ x, 0 ≤ f x) (gnn : ∀ x, 0 ≤ g x) : LC (fun x => f x * g x) := by
  intro i j hij
  have h := mul_le_mul (hf i j hij) (hg i j hij)
    (mul_nonneg (gnn _) (gnn _)) (mul_nonneg (fnn _) (fnn _))
  dsimp
  nlinarith only [h]

private theorem lc_bump (f : ℤ → ℤ) (hf : LC f) : LC (fun k => f k + f (k-1)) := by
  intro i j hij
  have h1 := hf i j hij
  have h2 := hf (i-1) j (by omega)
  have h3 := hf (i-1) (j-1) (by omega)
  have h4 : f (i-1) * f j ≤ f i * f (j-1) := by
    rcases eq_or_lt_of_le hij with he | he
    · subst j; rw [mul_comm]
    · simpa using hf i (j-1) (by omega)
  simp only [sub_add_cancel] at h3
  dsimp
  simp only [add_sub_cancel_right]
  nlinarith only [h1, h2, h3, h4]

private theorem lc_weight (n : ℕ) : LC (wt n) := by
  apply lc_product
  · intro i j hij
    dsimp
    by_cases h : 0 ≤ i
    · repeat' rw [max_eq_left (by omega)]
      nlinarith only [hij]
    · rw [max_eq_right (show i-1+1 ≤ 0 by omega), zero_mul]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · intro i j hij
    dsimp
    by_cases h : 0 ≤ (n:ℤ)-(j+1)
    · repeat' rw [max_eq_left (by omega)]
      nlinarith only [hij]
    · rw [max_eq_right (show (n:ℤ)-(j+1) ≤ 0 by omega), mul_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact fun x => le_max_right _ _
  · exact fun x => le_max_right _ _

private theorem Fstep (n : ℕ) (hn : 0 < n) (k : ℤ) :
    F (n+1) k = wt n k * F n k + wt n (k-1) * F n (k-1) := by
  unfold F wt
  push_cast
  rw [E]
  have t1 : fac k * fac ((n:ℤ)+1-1-k) * ((k+1)*E n k) =
      max (k+1) 0 * max ((n:ℤ)-k) 0 * (fac k * fac ((n:ℤ)-1-k) * E n k) := by
    by_cases hl : k < 0
    · rw [e_neg _ _ hl]; ring
    by_cases hh : (n:ℤ) ≤ k
    · rw [e_top_zero _ _ hn hh]; ring
    rw [max_eq_left (by omega), max_eq_left (by omega),
      show (n:ℤ)+1-1-k = n-k by ring, fac_step ((n:ℤ)-k) (by omega),
      show (n:ℤ)-k-1 = n-1-k by ring]
    ring
  have t2 : fac k * fac ((n:ℤ)+1-1-k) * (((n:ℤ)+1-k)*E n (k-1)) =
      max (k-1+1) 0 * max ((n:ℤ)-(k-1)) 0 * (fac (k-1) * fac ((n:ℤ)-1-(k-1)) * E n (k-1)) := by
    by_cases hl : k ≤ 0
    · rw [e_neg _ _ (show k-1<0 by omega)]; ring
    by_cases hh : (n:ℤ) ≤ k-1
    · rw [e_top_zero _ _ hn hh]; ring
    rw [max_eq_left (by omega), max_eq_left (by omega), fac_step k (by omega),
      show (n:ℤ)-1-(k-1) = n+1-1-k by ring]
    ring
  rw [mul_add, t1, t2]

private theorem normalized (n : ℕ) (hn : 0 < n) : LC (F n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      intro i j hij
      have nn (k : ℤ) : 0 ≤ F 1 k := mul_nonneg (mul_nonneg (fac_pos _).le (fac_pos _).le) (e_nonneg _ _)
      by_cases hi : i-1 < 0
      · rw [show F 1 (i-1) = 0 by simp [F, e_neg 1 _ hi], zero_mul]
        exact mul_nonneg (nn i) (nn j)
      · have hj : E 1 (j+1) = 0 := e_top_zero _ _ (by decide) (by omega)
        change F 1 (i-1) * F 1 (j+1) ≤ _
        rw [show F 1 (j+1) = 0 by simp [F, hj], mul_zero]
        exact mul_nonneg (nn i) (nn j)
    · have hn1 : 0 < n := by omega
      have he : F (n+1) = fun k => wt n k * F n k + wt n (k-1) * F n (k-1) :=
        funext (Fstep n hn1)
      rw [he]
      apply lc_bump _ (lc_product (lc_weight n) (ih hn1) _ _)
      · exact fun k => mul_nonneg (le_max_right _ _) (le_max_right _ _)
      · exact fun k => mul_nonneg (mul_nonneg (fac_pos _).le (fac_pos _).le) (e_nonneg _ _)

theorem eulerianNewton (n : ℕ) (k : ℤ) (hk : 1 ≤ k) (hkn : k+2 ≤ n) :
    (k+1)*((n:ℤ)-k) * (E n (k-1) * E n (k+1)) ≤
      ((k+1)*((n:ℤ)-k)-n) * (E n k)^2 := by
  let u := fac (k-1) * fac ((n:ℤ)-2-k)
  have hu : 0 < u := mul_pos (fac_pos _) (fac_pos _)
  have f0 := fac_step k (by omega)
  have f1 := fac_step (k+1) (by omega)
  rw [add_sub_cancel_right] at f1
  have g0 := fac_step ((n:ℤ)-1-k) (by omega)
  rw [show (n:ℤ)-1-k-1 = n-2-k by ring] at g0
  have g1 := fac_step ((n:ℤ)-k) (by omega)
  rw [show (n:ℤ)-k-1 = n-1-k by ring] at g1
  have l : F n (k-1) = u * ((n:ℤ)-k) * ((n:ℤ)-1-k) * E n (k-1) := by
    unfold F u
    rw [show (n:ℤ)-1-(k-1) = n-k by ring, g1, g0]; ring
  have m : F n k = u * k * ((n:ℤ)-1-k) * E n k := by
    unfold F u; rw [f0,g0]; ring
  have r : F n (k+1) = u * (k+1) * k * E n (k+1) := by
    unfold F u
    rw [show (n:ℤ)-1-(k+1) = n-2-k by ring, f1, f0]; ring
  have t := normalized n (by omega) k k (le_refl _)
  rw [l, m, r] at t
  have hp : 0 < u^2*k*((n:ℤ)-1-k) :=
    mul_pos (mul_pos (sq_pos_of_pos hu) (by omega)) (by omega)
  apply le_of_mul_le_mul_left (a := u^2*k*((n:ℤ)-1-k)) _ hp
  convert t using 1 <;> ring

private def deficit (n : ℕ) (k : ℤ) : ℤ :=
  5*E (n-2) (k-1) + (2*(n:ℤ)-3) * (E (n-3) (k-1) + E (n-3) (k-2))

private theorem coeff_eq (n : ℕ) (k : ℤ) : twiceW n k = 2*E n k - deficit n k := by
  unfold twiceW deficit; ring

private theorem deficit_nn (n : ℕ) (hn : 4 ≤ n) (k : ℤ) : 0 ≤ deficit n k := by
  unfold deficit
  exact add_nonneg (mul_nonneg (by decide) (e_nonneg _ _))
    (mul_nonneg (by omega) (add_nonneg (e_nonneg _ _) (e_nonneg _ _)))

private theorem deficit_symm (n : ℕ) (hn : 4 ≤ n) (k : ℤ) :
    deficit n ((n:ℤ)-1-k) = deficit n k := by
  unfold deficit
  have h2 : ((n-2:ℕ):ℤ) = (n:ℤ)-2 := by omega
  have h3 : ((n-3:ℕ):ℤ) = (n:ℤ)-3 := by omega
  rw [show (n:ℤ)-1-k-1 = ((n-2:ℕ):ℤ)-1-(k-1) by omega, e_symm' (n-2) (by omega),
    show ((n-2:ℕ):ℤ)-1-(k-1) = ((n-3:ℕ):ℤ)-1-(k-2) by omega, e_symm' (n-3) (by omega),
    show (n:ℤ)-1-k-2 = ((n-3:ℕ):ℤ)-1-(k-1) by omega, e_symm' (n-3) (by omega)]
  ring

private theorem outer_E (n : ℕ) (hn : 5 ≤ n) : 4*((n:ℤ)+1) ≤ E n 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [E, show (1:ℤ)-1 = 0 by decide, e_one]; push_cast; omega

private theorem outer_bound (n : ℕ) (hn : 5 ≤ n) :
    (1+1)*((n:ℤ)-1) * deficit n 1 ≤ n * E n 1 := by
  have h : deficit n 1 = 2*((n:ℤ)+1) := by
    unfold deficit
    rw [show (1:ℤ)-1=0 by decide, show (1:ℤ)-2= -1 by decide, e_one, e_one, e_neg _ _ (by decide)]
    ring
  rw [h]
  have a := mul_le_mul_of_nonneg_left (outer_E n hn) (show 0 ≤ (n:ℤ) by omega)
  nlinarith only [a, show 0 ≤ (n:ℤ)+1 by omega]

private theorem middle_bound (m : ℕ) (k : ℤ) (hn : 8 ≤ m+3)
    (hk : 2 ≤ k) (hk' : k ≤ m) :
    (k+1)*((m:ℤ)+3-k)*deficit (m+3) k ≤ ((m:ℤ)+3)*E (m+3) k := by
  let b := E (m+1) (k-1)
  let c := E m (k-1) + E m (k-2)
  have d : deficit (m+3) k = 5*b + (2*((m:ℤ)+3)-3)*c := by
    simp [deficit, b, c]
  have rB : b = k*E m (k-1) + ((m:ℤ)+2-k)*E m (k-2) := by
    dsimp [b]; rw [E, show k-1-1 = k-2 by ring]; ring
  have hbc : 2*c ≤ b := by
    rw [rB]; dsimp [c]
    nlinarith only [mul_nonneg (show 0 ≤ k-2 by omega) (e_nonneg m (k-1)),
      mul_nonneg (show 0 ≤ (m:ℤ)-k by omega) (e_nonneg m (k-2))]
  have rA : E (m+3) k =
      (k+1)^2 * E (m+1) k +
      (2*((k+1)*((m:ℤ)+3-k))-((m:ℤ)+4))*b +
      ((m:ℤ)+3-k)^2 * E (m+1) (k-2) := by
    dsimp [b]
    change (k+1)*((k+1)*E (m+1) k + ((m+1:ℕ)+1-k : ℤ)*E (m+1) (k-1)) +
      ((m+2:ℕ)+1-k : ℤ)*((k-1+1)*E (m+1) (k-1) + ((m+1:ℕ)+1-(k-1) : ℤ)*E (m+1) (k-1-1)) = _
    rw [show k-1-1 = k-2 by ring]; push_cast; ring
  have ha := add_nonneg (mul_nonneg (sq_nonneg (k+1)) (e_nonneg (m+1) k))
    (mul_nonneg (sq_nonneg ((m:ℤ)+3-k)) (e_nonneg (m+1) (k-2)))
  have hb : 0 ≤ b := e_nonneg _ _
  have H := interiorBound ((m:ℤ)+3) k (2*E (m+3) k) (2*b) (2*c) (deficit (m+3) k)
    (by omega) hk (by omega) (by omega) (by omega) (by nlinarith only [ha,rA]) (by nlinarith only [d])
  linarith only [H]

private theorem deficit_bound (n : ℕ) (hn : 8 ≤ n) (k : ℤ) (hk : 1 ≤ k) (hk' : k+2 ≤ n) :
    (k+1)*((n:ℤ)-k)*deficit n k ≤ n * E n k := by
  by_cases hl : k = 1
  · subst k; exact outer_bound n (by omega)
  by_cases hr : k = (n:ℤ)-2
  · have h := outer_bound n (by omega)
    rw [← deficit_symm n (by omega) 1, ← e_symm' n (by omega) 1,
      show (n:ℤ)-1-1 = k by omega] at h
    rw [hr] at h ⊢
    nlinarith only [h]
  let m := n-3
  have e : n = m+3 := by dsimp [m]; omega
  have h := middle_bound m k (by omega) (by omega) (by omega)
  simpa only [e, Nat.cast_add, Nat.cast_ofNat] using h

private theorem nn_row (n : ℕ) (hn : 8 ≤ n) (k : ℤ) (hk : 0 ≤ k) (he : k < n) :
    0 ≤ twiceW n k := by
  rw [coeff_eq]
  have zz : deficit n 0 = 0 := by
    simp [deficit, e_neg _ (-1) (by decide), e_neg _ (-2) (by decide)]
  by_cases hz : k = 0
  · rw [hz, zz, e_one]; decide
  by_cases hs : k = (n:ℤ)-1
  · have h : deficit n k = 0 := by
      simpa [hs] using (deficit_symm n (by omega) 0).trans zz
    rw [h]; linarith only [e_nonneg n k]
  have hq := deficit_bound n hn k (by omega) (by omega)
  have hprod := mul_nonneg hk (show 0 ≤ (n:ℤ)-1-k by omega)
  have hp : (n:ℤ) ≤ (k+1)*(n-k) := by nlinarith only [hprod]
  have hle : deficit n k ≤ E n k := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hp (deficit_nn n (by omega) k)).trans hq) (by omega)
  linarith only [hle, e_nonneg n k]

/-- Every interior coefficient of the doubled integer form of (5) is strictly log-concave. -/
theorem formula_strict (n : ℕ) (k : ℤ) (hn : 4 ≤ n) (hk : 1 ≤ k) (he : k+2 ≤ n) :
    twiceW n (k-1) * twiceW n (k+1) < (twiceW n k)^2 := by
  by_cases hn8 : 8 ≤ n
  · let p := (k+1)*((n:ℤ)-k)
    have hp : 0 < p := mul_pos (by omega) (by omega)
    have ht := eulerianNewton n k hk he
    change p * (E n (k-1) * E n (k+1)) ≤ (p-n) * (E n k)^2 at ht
    have hb := deficit_bound n hn8 k hk he
    change p * deficit n k ≤ n * E n k at hb
    have ha : 0 < 2 * E n k := mul_pos (by decide) (e_pos _ _ (by omega) (by omega))
    have H := newtonTransfer n p (2*E n k) (deficit n k)
      ((2*E n (k-1))*(2*E n (k+1))) (by omega) hp ha
      (by nlinarith only [ht]) (by nlinarith only [hb])
    rw [← coeff_eq] at H
    have upper (j : ℤ) : twiceW n j ≤ 2*E n j := by
      rw [coeff_eq]; linarith only [deficit_nn n (by omega) j]
    apply lt_of_le_of_lt _ H
    exact mul_le_mul (upper _) (upper _) (nn_row n hn8 _ (by omega) (by omega))
      (mul_nonneg (by decide) (e_nonneg _ _))
  · have hn7 : n ≤ 7 := by omega
    have hu : k ≤ (n:ℤ) - 2 := by omega
    interval_cases n <;> norm_num at hu <;> interval_cases k <;> decide

def statisticSum (ls : List (List ℕ)) (f : ℕ → ℤ) : ℤ :=
  (ls.map (fun l => f (descents l))).sum

/-- Slots after the first letter. Insertion after a descent, or at the end,
preserves the old number of descents. All other internal slots add one. -/
private theorem after_slots (z a : ℕ) (t : List ℕ)
    (ha : a < z) (ht : ∀ x ∈ t, x < z) (f : ℕ → ℤ) :
    statisticSum ((List.permutations'Aux z t).map (List.cons a)) f =
      ((descents (a::t) : ℤ)+1) * f (descents (a::t)) +
      ((t.length : ℤ) - descents (a::t)) * f (descents (a::t)+1) := by
  induction t generalizing a f with
  | nil => simp [statisticSum, List.permutations'Aux, descents, Nat.not_lt_of_ge ha.le]
  | cons b t ih =>
    have hb := ht b List.mem_cons_self
    have ht' := fun (x : ℕ) (hx : x ∈ t) => ht x (List.mem_cons_of_mem _ hx)
    let d := if a > b then 1 else 0
    have split_slots :
        statisticSum ((List.permutations'Aux z (b :: t)).map (List.cons a)) f =
        f (1 + descents (b::t)) +
          statisticSum ((List.permutations'Aux z t).map (List.cons b))
            (fun v => f (d + v)) := by
      simp only [List.permutations'Aux, List.map_cons, statisticSum, List.sum_cons,
        List.map_map, Function.comp_def, descents, if_neg (Nat.not_lt_of_ge ha.le),
        if_pos hb, Nat.zero_add]
      rfl
    rw [split_slots, ih b hb ht' (fun v => f (d+v))]
    change f (1+descents (b::t)) + _ = ((↑(d+descents (b::t)) : ℤ)+1) *
      f (d+descents (b::t)) + ((↑(b::t).length:ℤ)-↑(d+descents (b::t))) * f (d+descents (b::t)+1)
    by_cases h : a > b
    · simp [d, h, Nat.add_assoc, Nat.add_comm 1 (descents (b::t))]; ring
    · simp [d, h, Nat.add_comm 1 (descents (b::t))]; ring

private theorem all_slots (z : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < z) (f : ℕ → ℤ) :
    statisticSum (List.permutations'Aux z l) f =
    ((descents l : ℤ)+1)*f (descents l) + ((l.length:ℤ)-descents l)*f (descents l+1) := by
  cases l with
  | nil => simp [statisticSum, List.permutations'Aux, descents]
  | cons a t =>
    have h := after_slots z a t (hl _ List.mem_cons_self)
      (fun x hx => hl _ (List.mem_cons_of_mem _ hx)) f
    change f (descents (z::a::t)) + statisticSum ((List.permutations'Aux z t).map (List.cons a)) f = _
    rw [h, show descents (z::a::t) = descents (a::t)+1 by
      simp only [descents, if_pos (hl a List.mem_cons_self), Nat.add_comm 1]]
    simp only [List.length_cons, Nat.cast_add_one]
    ring

private def atom (k : ℤ) (d : ℕ) : ℤ := if (d:ℤ) = k then 1 else 0

private theorem single_row (n d : ℕ) (k : ℤ) :
    ((d:ℤ)+1)*atom k d + ((n:ℤ)-d)*atom k (d+1) =
    (k+1)*atom k d + ((n:ℤ)+1-k)*atom (k-1) d := by
  unfold atom
  push_cast
  split_ifs <;> omega

private theorem insert_sum (n : ℕ) (ls : List (List ℕ))
    (hl : ∀ l ∈ ls, l.length = n ∧ ∀ x ∈ l, x < n+1) (k : ℤ) :
    statisticSum (ls.flatMap (List.permutations'Aux (n+1))) (atom k) =
    (k+1)*statisticSum ls (atom k) + ((n:ℤ)+1-k)*statisticSum ls (atom (k-1)) := by
  induction ls with
  | nil => simp [statisticSum]
  | cons l ls ih =>
    obtain ⟨hlen,hlt⟩ := hl l List.mem_cons_self
    have hi := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h := all_slots (n+1) l hlt (atom k)
    rw [hlen, single_row] at h
    simp only [List.flatMap_cons, statisticSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at h hi ⊢
    rw [h, hi]; ring

private theorem descending_enum (n : ℕ) (k : ℤ) :
    statisticSum (List.range' 1 n).reverse.permutations' (atom k) = E n k := by
  induction n generalizing k with
  | zero => simp [List.permutations', statisticSum, atom, descents, E, eq_comm]
  | succ n ih =>
    rw [show (List.range' 1 (n+1)).reverse = (n+1) :: (List.range' 1 n).reverse by
      rw [List.range'_concat]; simp [Nat.add_comm]]
    change statisticSum ((List.range' 1 n).reverse.permutations'.flatMap (List.permutations'Aux (n+1))) (atom k) = _
    rw [insert_sum n _ _ k, E, ih k, ih (k-1)]
    intro l hl
    have hperm := List.mem_permutations'.mp hl
    refine ⟨by simpa using hperm.length_eq, ?_⟩
    intro x hx
    have h := (List.mem_range'_1.mp (List.mem_reverse.mp (hperm.mem_iff.mp hx))).2
    omega

private theorem all_enum (n : ℕ) (k : ℤ) :
    statisticSum (List.range' 1 n).permutations (atom k) = E n k := by
  rw [← descending_enum]
  apply List.Perm.sum_eq
  apply List.Perm.map
  exact (List.permutations_perm_permutations' _).trans (List.reverse_perm _).symm.permutations'

def A (n : ℕ) : ℝ[X] := enumerator (List.range' 1 n).permutations

private def coeffZ (p : ℝ[X]) : ℤ → ℝ
  | .ofNat j => p.coeff j
  | .negSucc _ => 0

private theorem zadd (p q : ℝ[X]) (k : ℤ) :
    coeffZ (p+q) k = coeffZ p k + coeffZ q k := by cases k <;> simp [coeffZ, coeff_add]

private theorem zsub (p q : ℝ[X]) (k : ℤ) :
    coeffZ (p-q) k = coeffZ p k - coeffZ q k := by cases k <;> simp [coeffZ, coeff_sub]

private theorem zcmul (c : ℝ) (p : ℝ[X]) (k : ℤ) :
    coeffZ (C c * p) k = c * coeffZ p k := by cases k <;> simp [coeffZ, coeff_C_mul]

private theorem zshift (p : ℝ[X]) (k : ℤ) :
    coeffZ (X*p) k = coeffZ p (k-1) := by
  cases k with
  | ofNat j =>
    cases j with
    | zero => exact coeff_X_mul_zero _
    | succ j =>
      rw [show Int.ofNat (j+1)-1 = Int.ofNat j by
        change ((j:ℤ)+1)-1 = (j:ℤ)
        ring]
      exact coeff_X_mul p j
  | negSucc j => rfl

private theorem zpow (d : ℕ) (k : ℤ) : coeffZ (X^d) k = (atom k d : ℝ) := by
  cases k with
  | ofNat j =>
    change ((X : ℝ[X])^d).coeff j = _
    rw [coeff_X_pow]; unfold atom
    by_cases h : d = j
    · subst d; simp
    · simp [h, Ne.symm h]
  | negSucc j => simp [coeffZ, atom]

private theorem zenum (ls : List (List ℕ)) (k : ℤ) :
    coeffZ (enumerator ls) k = (statisticSum ls (atom k) : ℝ) := by
  induction ls with
  | nil => cases k <;> simp [statisticSum, enumerator, coeffZ]
  | cons l ls ih =>
    change coeffZ ((X : ℝ[X])^descents l + enumerator ls) k =
      ((atom k (descents l) + statisticSum ls (atom k) : ℤ) : ℝ)
    rw [zadd, zpow, ih, Int.cast_add]

/-- The Eulerian recurrence counts descents of actual permutations, including padded zeros. -/
theorem coeff_A (n : ℕ) (k : ℤ) : coeffZ (A n) k = (E n k : ℝ) := by
  rw [A, zenum, all_enum]

/-- Theorem 1, equation (5) of Zhang and Kitaev, with denominators cleared.
Both A and W are genuine permutation generating polynomials. -/
def KZAt (n : ℕ) : Prop :=
  C 2 * W n = C 2 * A n - C 5 * (X*A (n-2)) -
    C (2*(n:ℝ)-3) * (X*(X+1)*A (n-3))

theorem coeff_of_KZ (n : ℕ) (hkz : KZAt n) (k : ℤ) :
    2 * coeffZ (W n) k = (twiceW n k : ℝ) := by
  unfold KZAt at hkz
  rw [show X*(X+1)*A (n-3) = X*(X*A (n-3)) + X*A (n-3) by ring] at hkz
  have h := congrArg (fun p : ℝ[X] => coeffZ p k) hkz
  dsimp only at h
  simp only [zsub, zcmul, zadd, zshift, coeff_A, show k-1-1=k-2 by ring] at h
  rw [h]
  unfold twiceW
  push_cast
  ring

theorem west_strict_of_KZ (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k+2 ≤ n) (hkz : KZAt n) :
    w n (k-1) * w n (k+1) < (w n k)^2 := by
  have H := formula_strict n k hn (by omega) (by omega)
  have H' : (twiceW n ((k:ℤ)-1) : ℝ) * (twiceW n ((k:ℤ)+1) : ℝ) <
      (twiceW n k : ℝ)^2 := by exact_mod_cast H
  have atNat (j : ℕ) : (twiceW n (j:ℤ) : ℝ) = 2*(w n j : ℝ) := by
    rw [← coeff_of_KZ n hkz]
    change 2*(W n).coeff j = _
    rw [coeff_W]
  rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,
      show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,
      atNat, atNat, atNat] at H'
  have h : (w n (k-1) : ℝ)* w n (k+1) < (w n k : ℝ)^2 := by nlinarith only [H']
  exact_mod_cast h

/-- Endpoint form of Newton's inequality for a product of real linear factors. -/
def factors (s : Multiset ℝ) : ℝ[X] := (s.map (fun r => X - C r)).prod

private theorem factors_cons (s : Multiset ℝ) (r : ℝ) :
    factors (r ::ₘ s) = factors s * (X - C r) := by simp [factors, mul_comm]

private theorem endpoint (s : Multiset ℝ) :
    2 * (s.card : ℝ) * (factors s).coeff 0 * (factors s).coeff 2 ≤
      ((s.card : ℝ) - 1) * (factors s).coeff 1 ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [factors, coeff_one]
  | cons r s ih =>
    by_cases hs : s = 0
    · subst s
      simp [factors, coeff_sub, coeff_X, coeff_C]
    · have hm : 0 < (s.card : ℝ) := by exact_mod_cast Multiset.card_pos.mpr hs
      rw [factors_cons, Multiset.card_cons, Nat.cast_add_one]
      have h0 : (factors s * (X - C r)).coeff 0 = -(factors s).coeff 0 * r := by
        simp [mul_sub, coeff_sub, coeff_mul_C]
      rw [h0, show 2 = 1 + 1 by rfl, coeff_mul_X_sub_C, coeff_mul_X_sub_C (a := 0)]
      change 2 * ((s.card : ℝ) + 1) * (-(factors s).coeff 0 * r) *
        ((factors s).coeff 1 - (factors s).coeff 2 * r) ≤
        ((s.card : ℝ) + 1 - 1) * ((factors s).coeff 0 - (factors s).coeff 1 * r)^2
      have hweighted := mul_nonneg
        (mul_nonneg (sq_nonneg r) (show 0 ≤ (s.card : ℝ) + 1 by linarith))
        (sub_nonneg.mpr ih)
      apply le_of_mul_le_mul_left (a := (s.card : ℝ)) _ hm
      nlinarith only [hweighted, sq_nonneg ((s.card : ℝ) * (factors s).coeff 0 +
        r * (factors s).coeff 1)]

theorem newton_endpoint (p : ℝ[X]) (h : p.roots.card = p.natDegree) :
    2 * (p.natDegree : ℝ) * p.coeff 0 * p.coeff 2 ≤
      ((p.natDegree : ℝ) - 1) * p.coeff 1 ^ 2 := by
  have he : C p.leadingCoeff * factors p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C h
  have H := endpoint p.roots
  rw [h] at H
  have hcoef (j : ℕ) : p.coeff j = p.leadingCoeff * (factors p.roots).coeff j := by
    calc p.coeff j = (C p.leadingCoeff * factors p.roots).coeff j := congrArg (fun q : ℝ[X] => q.coeff j) he.symm
         _ = _ := coeff_C_mul _
  rw [hcoef 0, hcoef 1, hcoef 2]
  nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg p.leadingCoeff)]

/-- Normalized Newton inequality, with the center at i + 1. -/
theorem newton (i : ℕ) (p : ℝ[X]) (h : p.roots.card = p.natDegree)
    (hi : i + 2 ≤ p.natDegree) :
    ((i : ℝ) + 2) * ((p.natDegree : ℝ) - i) * p.coeff i * p.coeff (i+2) ≤
    ((i : ℝ) + 1) * ((p.natDegree : ℝ) - i - 1) * p.coeff (i+1)^2 := by
  induction i generalizing p with
  | zero => simpa using newton_endpoint p h
  | succ i ih =>
    have h1 := p.card_roots_le_derivative
    have h2 := p.derivative.card_roots'
    have h3 := p.natDegree_derivative_le
    have deg : p.derivative.natDegree + 1 = p.natDegree := by omega
    have hc : (p.derivative.natDegree : ℝ) + 1 = p.natDegree := by exact_mod_cast deg
    have T := ih p.derivative (by omega) (by omega)
    simp only [coeff_derivative, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at T
    simp only [Nat.cast_succ]
    have hh : 0 < ((i : ℝ) + 1) * ((i : ℝ) + 2) := by positivity
    apply le_of_mul_le_mul_left (a := ((i : ℝ) + 1) * ((i : ℝ) + 2)) _ hh
    rw [← hc]
    convert T using 1 <;> ring

theorem descents_le (l : List ℕ) : descents l ≤ l.length - 1 := by
  induction l using descents.induct with
  | case1 a b l ih => simp only [descents, List.length_cons] at *; split <;> omega
  | case2 l h => cases l with
                 | nil => simp [descents]
                 | cons a l => cases l with
                               | nil => simp [descents]
                               | cons b l => exact (h a b l rfl).elim

theorem degree_W (n : ℕ) : (W n).natDegree ≤ n - 1 := by
  have bound (ls : List (List ℕ)) (H : ∀ l ∈ ls, l.length = n) :
      (enumerator ls).natDegree ≤ n-1 := by
    induction ls with
    | nil => simp [enumerator]
    | cons l ls ih =>
      change (X ^ descents l + enumerator ls).natDegree ≤ _
      apply natDegree_add_le_of_degree_le
      · simpa [H l List.mem_cons_self] using descents_le l
      · exact ih (fun q h => H q (List.mem_cons_of_mem _ h))
  apply bound
  intro l hl
  have hm := (List.perm_of_mem_permutations (List.mem_filter.mp hl).1).length_eq
  simpa using hm

private theorem positive_factors (s : Multiset ℝ) (hs : ∀ r ∈ s, r < 0) (k : ℕ) :
    0 ≤ (factors s).coeff k ∧ (k ≤ s.card → 0 < (factors s).coeff k) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => by_cases h : k = 0 <;> simp [factors, coeff_one, h]
  | cons r s ih =>
    have hr := hs r (Multiset.mem_cons_self r s)
    have hs' : ∀ a ∈ s, a < 0 := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    rw [factors_cons, Multiset.card_cons]
    cases k with
    | zero =>
      have hf := (ih hs' 0).2 (Nat.zero_le _)
      simp only [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub]
      have := mul_neg_of_pos_of_neg hf hr
      constructor <;> intros <;> linarith
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have ha := (ih hs' k).1
      have hb := mul_nonpos_of_nonneg_of_nonpos (ih hs' (k+1)).1 hr.le
      constructor
      · linarith
      · intro hk
        have := (ih hs' k).2 (by omega)
        linarith

theorem nonzero_coeff (p : ℝ[X]) (hp : p ≠ 0) (h : p.roots.card = p.natDegree)
    (hr : ∀ r ∈ p.roots, r < 0) (k : ℕ) (hk : k ≤ p.natDegree) : p.coeff k ≠ 0 := by
  have he : C p.leadingCoeff * factors p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C h
  have hcoef := congrArg (fun q : ℝ[X] => q.coeff k) he
  change (C p.leadingCoeff * factors p.roots).coeff k = p.coeff k at hcoef
  rw [coeff_C_mul] at hcoef
  rw [← hcoef]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) ((positive_factors p.roots hr k).2 (by omega)).ne'

/-- Shi-Mei Ma, arXiv:2611.37621v1, Theorem 4.1, in terms of the actual enumerator. -/
def MaAt (n : ℕ) : Prop :=
  (W n).roots.toFinset.card = n - 1 ∧ ∀ r ∈ (W n).roots, r < 0

theorem west_strict_of_Ma (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (hMa : MaAt n) :
    w n (k-1) * w n (k+1) < (w n k)^2 := by
  obtain ⟨hc, hr⟩ := hMa
  have hdeg := degree_W n
  have hfin := (W n).roots.toFinset_card_le
  have hroot := (W n).card_roots'
  have hfull : (W n).roots.card = (W n).natDegree := by omega
  have hd : (W n).natDegree + 1 = n := by omega
  have hne : W n ≠ 0 := by
    intro hz
    simp [hz] at hd
    omega
  cases k with
  | zero => omega
  | succ i =>
    have H := newton i (W n) hfull (by omega)
    have hz := nonzero_coeff (W n) hne hfull hr (i+1) (by omega)
    simp only [coeff_W] at H hz
    have hd' : 0 < ((W n).natDegree : ℝ) + 1 := by positivity
    have hg := mul_pos hd' (sq_pos_of_ne_zero hz)
    have hp : 0 < ((i : ℝ) + 2) * (((W n).natDegree : ℝ) - i) := by
      have hi : i < (W n).natDegree := by omega
      exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hi))
    have S : (w n i : ℝ) * w n (i+2) < (w n (i+1) : ℝ)^2 := by
      apply lt_of_mul_lt_mul_left (a := ((i : ℝ)+2)*(((W n).natDegree : ℝ)-i)) _ hp.le
      nlinarith only [H, hg]
    exact_mod_cast S

/-- Structural evaluator for the finite checks, proved equal to West's map. -/
private def boundedWest : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | t+1, l =>
    match l.max? with
    | none => []
    | some m => boundedWest t (l.take (l.idxOf m)) ++
      boundedWest t (l.drop (l.idxOf m + 1)) ++ [m]

private theorem bounded_correct (t : ℕ) (l : List ℕ) (hl : l.length ≤ t) :
    boundedWest t l = west l := by
  induction t generalizing l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l; rw [west]; rfl
  | succ t ih =>
    rw [west, boundedWest]
    cases h : l.max? with
    | none => rfl
    | some m =>
      have hi := List.idxOf_lt_length (List.max?_eq_some_iff'.mp h).1
      simp only
      rw [ih (l.take (l.idxOf m)) (by simp only [List.length_take]; omega),
          ih (l.drop (l.idxOf m + 1)) (by simp only [List.length_drop]; omega)]

private def smallRow (n : ℕ) : List ℕ :=
  let idn := List.range' 1 n
  let step := fun l : List ℕ => boundedWest l.length l
  let good := idn.permutations'.filter (fun l => (step^[n-3]) l == idn)
  (List.range n).map fun k => good.countP (fun l => descents l == k)

private theorem small_correct (n : ℕ) : (List.range n).map (w n) = smallRow n := by
  have h : (fun l : List ℕ => boundedWest l.length l) = west :=
    funext (fun l => bounded_correct _ _ (le_refl _))
  unfold smallRow
  simp only [h]
  apply List.map_congr_left
  intro k _
  exact List.Perm.countP_eq _ (List.Perm.filter _ (List.permutations_perm_permutations' _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem west_four : (List.range 4).map (w 4) = [1,6,6,1] := by
  rw [small_correct]; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem west_five : (List.range 5).map (w 5) = [1,20,49,20,1] := by
  rw [small_correct]; decide +kernel

theorem mem_sortable (n : ℕ) (l : List ℕ) :
    l ∈ sortable n ↔ l.Perm (List.range' 1 n) ∧ (west^[n-3]) l = List.range' 1 n := by
  simp [sortable, List.mem_permutations]

theorem nodup_sortable (n : ℕ) : (sortable n).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_permutations _ (List.nodup_range' 1)

theorem one_descent (n : ℕ) : E n 1 = (2:ℤ)^n - n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [E, ih, show (1:ℤ)-1=0 by decide, e_one, pow_succ]
    push_cast; ring

theorem formula_endpoints (n : ℕ) (hn : 4 ≤ n) :
    twiceW n 0 = 2 ∧ twiceW n ((n:ℤ)-1) = 2 := by
  have h : deficit n 0 = 0 := by
    simp [deficit, e_neg _ (-1) (by decide), e_neg _ (-2) (by decide)]
  have hd : deficit n ((n:ℤ)-1) = 0 := by simpa using (deficit_symm n hn 0).trans h
  have he : E n ((n:ℤ)-1) = 1 := by simpa using (e_symm' n (by omega) 0).trans (e_one n)
  simp [coeff_eq, h, hd, e_one, he]

#print axioms west_strict_of_KZ
#print axioms west_strict_of_Ma
#print axioms formula_strict
#print axioms coeff_A
#print axioms coeff_W
#print axioms eulerianNewton
#print axioms newton
#print axioms interiorBound
#print axioms newtonTransfer
#print axioms smallRows
#print axioms west_four
#print axioms west_five

#print axioms formula_endpoints

end
end Audit825
