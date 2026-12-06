import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix BigOperators
namespace Rotundus
variable {R : Type*} [CommRing R]

section Elimination
variable {m e : Type*} [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]

private def stack {u v w : Type*} (A : Matrix u w R) (B : Matrix v w R) :
    Matrix (u ⊕ v) w R := fun i => Sum.elim A B i

private lemma blocks_stack {u v w x y : Type*} [Fintype w] [Fintype x]
    (A : Matrix u w R) (B : Matrix u x R) (C : Matrix v w R) (D : Matrix v x R)
    (P : Matrix w y R) (Q : Matrix x y R) :
    fromBlocks A B C D * stack P Q = stack (A * P + B * Q) (C * P + D * Q) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, stack]

private lemma stack_pair {u v w x : Type*} [Fintype u] [Fintype v]
    (A : Matrix u w R) (B : Matrix v w R) (C : Matrix u x R) (D : Matrix v x R) :
    (stack A B)ᵀ * stack C D = Aᵀ * C + Bᵀ * D := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, stack]

private lemma det_exchange :
    (fromBlocks (0 : Matrix m m R) (1 : Matrix m m R) (1 : Matrix m m R) 0).det = (-1 : R) ^ Fintype.card m := by
  let I : Matrix m m R := 1
  let Z : Matrix m m R := 0
  have h : fromBlocks Z I I Z =
      fromBlocks I Z Z (-I) * fromBlocks I I Z I *
      fromBlocks I Z (-I) I * fromBlocks I I Z I := by
    simp [I, Z, Matrix.fromBlocks_multiply]
  change (fromBlocks Z I I Z).det = _
  rw [h]
  simp [I, Z, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg]

/-- Elimination of the two interior groups using the unit triangular minor. -/
private lemma bordered (T : Matrix m m R) (G J X : Matrix m e R) (K : Matrix e e R)
    (hT : T.det = 1) (hX : T * X = -G) :
    (fromBlocks (fromBlocks 0 T Tᵀ 0) (stack G J) (stack G J)ᵀ K).det =
    (-1 : R) ^ Fintype.card m * (K + Xᵀ * J + Jᵀ * X).det := by
  let A := fromBlocks 0 T Tᵀ 0
  let B := stack G J
  let Y := -(Tᵀ)⁻¹ * J
  let H := stack Y X
  have hu : IsUnit Tᵀ.det := by simp [Matrix.det_transpose, hT]
  have hY : Tᵀ * Y = -J := by
    simp only [Y, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hkill : A * H + B = 0 := by
    have hh : A * H = stack (-G) (-J) := by
      simp [A, H, blocks_stack, hX, hY]
    rw [hh]
    ext (i | i) j <;> simp [B, stack]
  have hcross : Gᵀ * Y = Xᵀ * J := by
    have hg : G = -(T * X) := by rw [hX, neg_neg]
    rw [hg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul,
      Matrix.mul_assoc, hY, Matrix.mul_neg, neg_neg]
  have hcorner : Bᵀ * H + K = K + Xᵀ * J + Jᵀ * X := by
    simp [B, H, stack_pair, hcross, add_comm, add_left_comm]
  have hex : A = fromBlocks (0 : Matrix m m R) 1 1 0 * fromBlocks Tᵀ 0 0 T := by
    simp [A, Matrix.fromBlocks_multiply]
  have hA : A.det = (-1 : R)^Fintype.card m := by
    rw [hex, Matrix.det_mul, det_exchange, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_transpose, hT, one_mul, mul_one]
  let N := fromBlocks A B Bᵀ K
  let E := fromBlocks (1 : Matrix (m ⊕ m) (m ⊕ m) R) H 0 (1 : Matrix e e R)
  have hNE : N * E = fromBlocks A 0 Bᵀ (K + Xᵀ * J + Jᵀ * X) := by
    simp [N, E, Matrix.fromBlocks_multiply, hkill, hcorner]
  have hE : E.det = 1 := by simp [E, Matrix.det_fromBlocks_zero₂₁]
  change N.det = _
  simpa only [Matrix.det_mul, hE, mul_one, Matrix.det_fromBlocks_zero₁₂, hA]
    using congrArg Matrix.det hNE
end Elimination

/-- The continuant matrix has unit superdiagonal and the weights on the subdiagonal. -/
def tri (a b : ℕ → R) (i j : ℕ) : R :=
  (if j = i then a i else 0) + (if j = i+1 then 1 else 0) +
  (if j+1 = i then b j else 0)

def corner (last i j : ℕ) : R :=
  if (i = 0 ∧ j = last) ∨ (i = last ∧ j = 0) then 1 else 0

def symmetricMatrix (k : ℕ) (a b : ℕ → R) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
  let C : Matrix (Fin k) (Fin k) R := fun i j => tri a b i j
  let F : Matrix (Fin k) (Fin k) R := fun i j => corner (k-1) i j
  fromBlocks F C Cᵀ (b (k-1) • F)


theorem tri_entry (a b : ℕ → R) (i j : ℕ) :
    tri a b i j = if i = j then a i else if j = i+1 then 1 else if i = j+1 then b j else 0 := by
  by_cases h : j = i
  · subst j
    simp [tri]
  by_cases hu : j = i+1
  · subst j
    simp [tri, show i+1+1 ≠ i by omega]
  by_cases hl : j+1 = i
  · subst i
    simp [tri, show j ≠ j+1+1 by omega]
  · simp [tri, h, Ne.symm h, hu, hl, Ne.symm hl]

theorem transpose_symmetricMatrix (k : ℕ) (a b : ℕ → R) :
    (symmetricMatrix k a b)ᵀ = symmetricMatrix k a b := by
  ext (i | i) (j | j) <;>
    simp [symmetricMatrix, Matrix.transpose_apply, corner, and_comm, or_comm]

abbrev M₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R

def step (a b : R) : M₂ R := !![a, -b; 1, 0]

/-- The terminal factor is on the right. -/
def transfer (a b : ℕ → R) : ℕ → M₂ R
  | 0 => 1
  | i+1 => transfer a b i * step (a i) (b i)

theorem transfer_eq_prod (a b : ℕ → R) (k : ℕ) :
    transfer a b k = ((List.range k).map fun i => step (a i) (b i)).prod := by
  induction k with
  | zero => simp [transfer]
  | succ k ih => simp [transfer, List.range_succ, ih]

theorem det_transfer (a b : ℕ → R) (k : ℕ) :
    (transfer a b k).det = ∏ i ∈ Finset.range k, b i := by
  induction k with
  | zero => simp [transfer]
  | succ k ih => simp [transfer, Matrix.det_mul, Matrix.det_fin_two (step _ _),
      step, ih, Finset.prod_range_succ]

private lemma pick (n j : ℕ) (f : ℕ → R) :
    ∑ i : Fin n, (if (i : ℕ) = j then f i else 0) =
      if j < n then f j else 0 := by
  by_cases hj : j < n
  · let p : Fin n := ⟨j,hj⟩
    have eq : ∀ i : Fin n, ((i : ℕ) = j) ↔ i = p := fun i => (@Fin.ext_iff n i p).symm
    simp [eq, hj, p]
  · simp [fun (i : Fin n) => Nat.ne_of_lt (lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hj)), hj]

private def prevTerm (b w : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => b i * w i

private lemma row_sum (a b w : ℕ → R) (n i : ℕ) (hi : i ≤ n) :
    ∑ j : Fin (n+1), tri a b i j * w j =
      a i * w i + (if i < n then w (i+1) else 0) + prevTerm b w i := by
  simp only [tri, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib]
  rw [pick (n+1) i (fun j => a i * w j), pick (n+1) (i+1) w,
    if_pos (Nat.lt_succ_of_le hi)]
  simp only [Nat.succ_lt_succ_iff]
  cases i with
  | zero => simp [prevTerm]
  | succ i =>
    simp only [Nat.succ.injEq, prevTerm]
    have hi' : i < n+1 := by omega
    rw [pick (n+1) i (fun j => b j * w j), if_pos hi']

private def x (s : Fin 2) : R := (1 : M₂ R) s 1
private def y (s : Fin 2) : R := (1 : M₂ R) s 0
private def v (a b : ℕ → R) (i : ℕ) (s : Fin 2) : R :=
  (-1 : R)^i * transfer a b i s 0

private lemma transfer_first (a b : ℕ → R) (i : ℕ) (s : Fin 2) :
    transfer a b (i+1) s 0 = transfer a b i s 0 * a i + transfer a b i s 1 := by
  simp [transfer, step, Matrix.mul_apply, Fin.sum_univ_two]

private lemma transfer_second (a b : ℕ → R) (i : ℕ) (s : Fin 2) :
    transfer a b (i+1) s 1 = -(transfer a b i s 0 * b i) := by
  simp [transfer, step, Matrix.mul_apply, Fin.sum_univ_two]

private lemma prev_v (a b : ℕ → R) (i : ℕ) (s : Fin 2) :
    prevTerm b (fun j => v a b j s) i + (if i = 0 then x s else 0) =
    (-1 : R)^i * transfer a b i s 1 := by
  cases i with
  | zero => simp [prevTerm, x, transfer]
  | succ i =>
    simp [prevTerm, v, pow_succ, transfer_second]
    ring

private lemma v_zero (a b : ℕ → R) (s : Fin 2) : v a b 0 s = y s := by
  simp [v, transfer, y]

private def pivot (n : ℕ) (a b : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => tri a b i (j.val+1)

private def topEdge (n : ℕ) (a b : ℕ → R) : Matrix (Fin n) (Fin 2) R :=
  fun i s => (if i.val = 0 then x s else 0) + tri a b i 0 * y s

private def bottomEdge (n : ℕ) (a b : ℕ → R) : Matrix (Fin n) (Fin 2) R :=
  fun i s => tri a b n (i.val+1) * x s + (if i.val+1 = n then b n * y s else 0)

private def endBlock (n : ℕ) (a b : ℕ → R) : M₂ R :=
  fun s r => tri a b n 0 * (x s * y r + y s * x r)

private def extend (n : ℕ) (a b : ℕ → R) : Matrix (Fin n) (Fin 2) R :=
  fun i s => v a b (i.val+1) s

private lemma det_pivot (n : ℕ) (a b : ℕ → R) : (pivot n a b).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [pivot, tri, show ∀ j : Fin n, j.val+1+1 ≠ j.val by intro j; omega]
  · intro i j h
    have h' : i.val < j.val := h
    simp [pivot, tri, show j.val ≠ i.val by omega, show j.val+1 ≠ i.val by omega, show j.val+1 ≠ i.val+1 by omega,
      show j.val+1+1 ≠ i.val by omega]

private lemma row_action (a b : ℕ → R) (n i : ℕ) (hi : i ≤ n) (s : Fin 2) :
    (∑ j : Fin (n+1), tri a b i j * v a b j s) + (if i = 0 then x s else 0) =
      if i < n then 0 else (-1 : R)^i * transfer a b (i+1) s 0 := by
  rw [row_sum a b (fun j => v a b j s) n i hi]
  have hc : a i * v a b i s +
      (prevTerm b (fun j => v a b j s) i + (if i = 0 then x s else 0)) =
      (-1 : R)^i * transfer a b (i+1) s 0 := by
    rw [prev_v, transfer_first]
    simp only [v]
    ring
  by_cases h : i < n
  · simp only [if_pos h]
    have hv : v a b (i+1) s = -((-1 : R)^i * transfer a b (i+1) s 0) := by
      simp [v, pow_succ]
    rw [hv, ← hc]
    ring
  · simpa only [if_neg h, add_zero, add_assoc] using hc

private lemma pivot_extend (a b : ℕ → R) (n : ℕ) :
    pivot n a b * extend n a b = -topEdge n a b := by
  ext i s
  have h := row_action a b n i (Nat.le_of_lt i.isLt) s
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, Fin.val_succ, v_zero, if_pos i.isLt] at h
  change (∑ j : Fin n, tri a b i (j.val+1) * v a b (j.val+1) s) =
    -((if i.val = 0 then x s else 0) + tri a b i 0 * y s)
  apply eq_neg_of_add_eq_zero_left
  linear_combination h

private lemma pick_last (n : ℕ) (hn : 0 < n) (f : ℕ → R) :
    ∑ j : Fin n, (if j.val+1 = n then f (j.val+1) else 0) = f n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.succ.injEq, pick (n+1) n (fun j => f (j+1)), Nat.lt_succ_self, if_true]

/-- The orientation in equation (3.12) places the weights on the superdiagonal. -/
def continuant (k : ℕ) (a b : ℕ → R) : R :=
  Matrix.det (n := Fin k) (fun i j => tri a b j i)

private lemma continuant_eq_first (k : ℕ) (a b : ℕ → R) :
    continuant k a b = transfer a b k 0 0 := by
  cases k with
  | zero => simp [continuant, transfer]
  | succ n =>
    let C : Matrix (Fin (n+1)) (Fin (n+1)) R := fun i j => tri a b i j
    let w : Fin (n+1) → R := fun j => v a b j 0
    let c : Fin (n+1) → R := fun i => ∑ j, w j • C i j
    let B := C.updateCol 0 c
    have hB : B.det = C.det := by
      simpa [B, c, w, v_zero, y] using C.det_updateCol_sum 0 w
    have hc (i : Fin (n+1)) : c i =
        if i.val < n then 0 else (-1 : R)^i.val * transfer a b (i.val+1) 0 0 := by
      simpa [c, C, w, smul_eq_mul, mul_comm, x, Matrix.one_apply] using
        row_action a b n i (by omega) 0
    have hminor : B.submatrix (Fin.last n).succAbove Fin.succ = pivot n a b := by
      ext i j
      simp [B, C, Matrix.submatrix_apply, Matrix.updateCol_ne, pivot]
    change Cᵀ.det = _
    rw [Matrix.det_transpose, ← hB, Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
    have htop (i : Fin n) : B i.castSucc 0 = 0 := by
      simp [B, Matrix.updateCol_self, hc, i.isLt]
    simp only [htop, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last,
      hminor, det_pivot, mul_one]
    change (-1 : R)^n * c (Fin.last n) = _
    rw [hc, Fin.val_last, if_neg (Nat.lt_irrefl _), ← mul_assoc, ← mul_pow]
    simp

private lemma transfer_head (a b : ℕ → R) (n : ℕ) :
    transfer a b (n+1) = step (a 0) (b 0) * transfer (fun i => a (i+1)) (fun i => b (i+1)) n := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
    change transfer a b (n+1) * step (a (n+1)) (b (n+1)) = _
    rw [ih, Matrix.mul_assoc]
    rfl

/-- Equation (4.22) for independent coefficients, including the empty interior at size two. -/
theorem trace_continuants (n : ℕ) (a b : ℕ → R) :
    (transfer a b (n+2)).trace =
    continuant (n+2) a b - b (n+1) * continuant n (fun i => a (i+1)) (fun i => b (i+1)) := by
  rw [Matrix.trace_fin_two, continuant_eq_first, transfer_second, continuant_eq_first]
  conv_lhs => arg 2; rw [transfer_head]
  simp [Matrix.mul_apply, Fin.sum_univ_two, step]
  ring

private lemma edge_pairing (a b : ℕ → R) (n : ℕ) (hn : 0 < n) (s r : Fin 2) :
    ((bottomEdge n a b)ᵀ * extend n a b) s r + tri a b n 0 * x s * y r =
    (-1 : R)^n * (x s * transfer a b (n+1) r 0 - y s * transfer a b (n+1) r 1) := by
  have hr := row_action a b n n (Nat.le_refl _) r
  rw [Fin.sum_univ_succ] at hr
  simp only [Fin.val_zero, Fin.val_succ, v_zero, if_neg (Nat.ne_of_gt hn), add_zero,
    if_neg (Nat.lt_irrefl n)] at hr
  have hh : ((bottomEdge n a b)ᵀ * extend n a b) s r =
      x s * (∑ j : Fin n, tri a b n (j.val+1) * v a b (j.val+1) r) +
      b n * y s * v a b n r := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bottomEdge, extend, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [pick_last n hn (fun j => b n * y s * v a b j r), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb : b n * v a b n r = -((-1 : R)^n * transfer a b (n+1) r 1) := by
    rw [transfer_second]
    simp only [v]
    ring
  rw [hh]
  linear_combination (x s) * hr + (y s) * hb

private def endForm (P : M₂ R) : M₂ R := fun s r =>
  (x s * P r 0 - y s * P r 1) + (x r * P s 0 - y r * P s 1)

private lemma reduced_end (a b : ℕ → R) (n : ℕ) (hn : 0 < n) :
    endBlock n a b + (extend n a b)ᵀ * bottomEdge n a b + (bottomEdge n a b)ᵀ * extend n a b =
    (-1 : R)^n • endForm (transfer a b (n+1)) := by
  have ht : (extend n a b)ᵀ * bottomEdge n a b = ((bottomEdge n a b)ᵀ * extend n a b)ᵀ := by
    simp
  rw [ht]
  ext s r
  simp only [Matrix.add_apply, Matrix.transpose_apply, endBlock, Matrix.smul_apply,
    smul_eq_mul, endForm]
  linear_combination edge_pairing a b n hn s r + edge_pairing a b n hn r s

private lemma det_endForm (P : M₂ R) : (endForm P).det = 4 * P.det - P.trace^2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, endForm, x, y, Matrix.one_apply]
  ring

private def place (n : ℕ) : ((Fin n ⊕ Fin n) ⊕ Fin 2) → (Fin (n+1) ⊕ Fin (n+1))
  | .inl (.inl i) => .inl i.castSucc
  | .inl (.inr i) => .inr i.succ
  | .inr s => if s = 0 then .inr 0 else .inl (Fin.last n)

private def layout (n : ℕ) : ((Fin n ⊕ Fin n) ⊕ Fin 2) ≃ (Fin (n+1) ⊕ Fin (n+1)) where
  toFun := place n
  invFun
    | .inl i => Fin.lastCases (.inr 1) (fun j => .inl (.inl j)) i
    | .inr i => Fin.cases (.inr 0) (fun j => .inl (.inr j)) i
  left_inv := by
    rintro ((i | i) | s)
    · simp [place]
    · simp [place]
    · fin_cases s <;> simp [place]
  right_inv := by
    rintro (i | i)
    · induction i using Fin.lastCases with
      | last => simp [place]
      | cast i => simp [place]
    · induction i using Fin.cases with
      | zero => simp [place]
      | succ i => simp [place]

private lemma layout_matrix (a b : ℕ → R) (n : ℕ) (hn : 0 < n) :
    (symmetricMatrix (n+1) a b).submatrix (layout n) (layout n) =
      fromBlocks (fromBlocks 0 (pivot n a b) (pivot n a b)ᵀ 0)
        (stack (topEdge n a b) (bottomEdge n a b))
        (stack (topEdge n a b) (bottomEdge n a b))ᵀ (endBlock n a b) := by
  have h0 (i : Fin n) : i.castSucc = 0 ↔ i.val = 0 := Fin.ext_iff
  have hlt (i : Fin n) : i.val ≠ n := Nat.ne_of_lt i.isLt
  ext ((i | i) | s) ((j | j) | r) <;>
    (try fin_cases s) <;> (try fin_cases r) <;>
    simp [symmetricMatrix, layout, place, Matrix.submatrix_apply, corner, pivot,
      topEdge, bottomEdge, stack, Matrix.transpose_apply, endBlock, x, y,
      Matrix.one_apply, h0, hlt, hn.ne', Ne.symm hn.ne', smul_eq_mul]

private lemma signed_det (a b : ℕ → R) (n : ℕ) (hn : 0 < n) :
    (-1 : R)^(n+1) * (symmetricMatrix (n+1) a b).det =
      (transfer a b (n+1)).trace^2 - 4 * ∏ i ∈ Finset.range (n+1), b i := by
  have hp : ((-1 : R)^n)^2 = 1 := by rw [pow_two, ← mul_pow]; simp
  rw [← Matrix.det_submatrix_equiv_self (layout n) (symmetricMatrix (n+1) a b),
    layout_matrix a b n hn, bordered _ _ _ _ _ (det_pivot n a b) (pivot_extend a b n),
    reduced_end a b n hn, Matrix.det_smul, Fintype.card_fin 2, hp, one_mul, det_endForm, det_transfer,
    Fintype.card_fin n, pow_succ]
  calc
    _ = ((-1 : R)^n)^2 *
          ((transfer a b (n+1)).trace^2 - 4 * ∏ i ∈ Finset.range (n+1), b i) := by ring
    _ = _ := by rw [hp, one_mul]

/-- The symmetric block determinant with independent coefficients over a commutative ring. -/
theorem symmetric_rotundus (k : ℕ) (hk : 2 ≤ k) (a b : ℕ → R) :
    (-1 : R)^k * (symmetricMatrix k a b).det =
    (((List.range k).map fun i => step (a i) (b i)).prod).trace^2 -
      4 * ∏ i ∈ Finset.range k, b i := by
  rw [← transfer_eq_prod]
  cases k with
  | zero => omega
  | succ n => exact signed_det a b n (by omega)

/-- The same symmetric determinant stated using the two tridiagonal determinants. -/
theorem symmetric_continuants (n : ℕ) (a b : ℕ → R) :
    (-1 : R)^(n+2) * (symmetricMatrix (n+2) a b).det =
      (continuant (n+2) a b - b (n+1) *
        continuant n (fun i => a (i+1)) (fun i => b (i+1)))^2 -
        4 * ∏ i ∈ Finset.range (n+2), b i := by
  rw [symmetric_rotundus (n+2) (by omega), ← transfer_eq_prod, trace_continuants]

def qInteger (q : R) (c : ℕ) : R := ∑ j ∈ Finset.range c, q^j

/-- The conjecture in section 5.3, as a ring identity in an arbitrary parameter. -/
theorem quantum_rotundus (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (q : R) :
    let a := fun i => qInteger q (c i)
    let b := fun i => q^(c i - 1)
    (-1 : R)^k * (symmetricMatrix k a b).det =
      (((List.range k).map fun i => step (a i) (b i)).prod).trace^2 -
      4 * q^(∑ i ∈ Finset.range k, (c i - 1)) := by
  dsimp only
  rw [symmetric_rotundus k hk, Finset.prod_pow_eq_pow_sum]

/-- In particular the equality holds in the polynomial ring itself. -/
theorem polynomial_rotundus (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) :
    let q := (Polynomial.X : Polynomial ℤ)
    let a := fun i => qInteger q (c i)
    let b := fun i => q^(c i - 1)
    (-1 : Polynomial ℤ)^k * (symmetricMatrix k a b).det =
      (((List.range k).map fun i => step (a i) (b i)).prod).trace^2 -
      4 * q^(∑ i ∈ Finset.range k, (c i - 1)) :=
  quantum_rotundus k hk c Polynomial.X

#print axioms trace_continuants
#print axioms symmetric_rotundus
#print axioms symmetric_continuants
#print axioms quantum_rotundus
#print axioms polynomial_rotundus

end Rotundus
