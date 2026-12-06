import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Prime.Basic

/-!
# Rational q-Catalan monotonicity at coprime endpoints up to three apart

The final theorem `RationalCatalan266.catalan_shortGaps` uses Gaussian
polynomials defined by q-Pascal and monic division in ℤ[X]. The original
profile statement and reduction from GapTwoCatalan266.lean appear first.
The endpoint proof uses a subtractive Euclidean algorithm on finite shifts.
The Gaussian shape proof uses real functions on binary words of fixed weight
and area. Adjacent swaps raise or lower the area and are adjoint. Below the
middle rank their commutator is positive, so the raising map is injective.

Tested with Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
-/


namespace RationalCatalan266

abbrev Profile := Int → Int

/-- Coefficients of the Gaussian polynomial of an h by w rectangle.
    Exponents run through the integers, with zero padding. -/
def rect : Nat → Nat → Int → Int
  | 0, _, k => if k = 0 then 1 else 0
  | _ + 1, 0, k => if k = 0 then 1 else 0
  | h + 1, w + 1, k =>
      rect (h + 1) w k + rect h (w + 1) (k - ((w + 1 : Nat) : Int))
termination_by h w _ => h + w

def bounded (p : Profile) : Prop :=
  (∃ lo : Int, ∀ k < lo, p k = 0) ∧ (∃ hi : Int, ∀ k > hi, p k = 0)

/-- Finite coefficient identity for (1 - X^a) h = (1 - X) g.
    For a > 0 this specifies h uniquely, equivalently [a]_X h = g. -/
def quotient (a : Nat) (g h : Profile) : Prop :=
  bounded h ∧ ∀ k, h k - h (k - (a : Int)) = g k - g (k - 1)

/-- Classical Gaussian symmetry and unimodality, in first-difference form. -/
def gaussianShape : Prop :=
  ∀ (m w : Nat) (j : Int),
    (2 * j ≤ (m : Int) * (w : Int) → rect m w (j - 1) ≤ rect m w j) ∧
    ((m : Int) * (w : Int) < 2 * j → rect m w j ≤ rect m w (j - 1))

/-- Classical integral polynomiality at coprime endpoints. -/
def endpointPolynomiality : Prop :=
  ∀ (a r : Nat), 0 < a → 0 < r → Nat.gcd a r = 1 →
    ∃ p : Profile, quotient a (rect (a - 1) r) p

def gapTwoStatement : Prop :=
  ∀ (a b : Nat), 0 < a → 0 < b → Nat.gcd a b = 1 → Nat.gcd a (b + 2) = 1 →
    ∃ small large : Profile,
      quotient a (rect (a - 1) b) small ∧
      quotient a (rect (a - 1) (b + 2)) large ∧
      ∀ k, small k ≤ large k

private theorem fromLeft (s lo center : Int) (p : Profile) (hs : 0 < s)
    (zeroBelow : ∀ j < lo, p j = 0)
    (rise : ∀ j, 2 * j ≤ center → p (j - s) ≤ p j)
    (k : Int) (hk : 2 * k ≤ center) : 0 ≤ p k := by
  by_cases h : k < lo
  · rw [zeroBelow k h]
  · have prev := fromLeft s lo center p hs zeroBelow rise (k - s) (by omega)
    exact Int.le_trans prev (rise k hk)
termination_by (k - lo + 1).toNat
decreasing_by omega

private theorem fromRight (s hi center : Int) (p : Profile) (hs : 0 < s)
    (zeroAbove : ∀ j > hi, p j = 0)
    (fall : ∀ j, center < 2 * j → p (j + s) ≤ p j)
    (k : Int) (hk : center < 2 * k) : 0 ≤ p k := by
  by_cases h : hi < k
  · rw [zeroAbove k h]
  · have next := fromRight s hi center p hs zeroAbove fall (k + s) (by omega)
    exact Int.le_trans next (fall k hk)
termination_by (hi - k + 1).toNat
decreasing_by omega

/-- The two thresholds for first differences may be one denominator step apart.
    The center parameter is doubled to avoid half-integral indices. -/
theorem quotientNonneg {a : Nat} (ha : 0 < a) {f h : Profile} (q : quotient a f h)
    (center : Int)
    (up : ∀ j, 2 * j ≤ center → f (j - 1) ≤ f j)
    (down : ∀ j, center + 2 * (a : Int) < 2 * j → f j ≤ f (j - 1)) :
    ∀ k, 0 ≤ h k := by
  obtain ⟨⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩, step⟩ := q
  intro k
  by_cases hk : 2 * k ≤ center
  · apply fromLeft (a : Int) lo center h (by omega) hlo _ k hk
    intro j hj
    have h1 := up j hj
    have h2 := step j
    omega
  · apply fromRight (a : Int) hi center h (by omega) hhi _ k (by omega)
    intro j hj
    have h1 := down (j + (a : Int)) (by omega)
    have h2 := step (j + (a : Int))
    rw [show j + (a : Int) - (a : Int) = j by omega] at h2
    omega

def shifted (m w : Nat) : Profile := fun k => rect m w (k - (w : Int))

private theorem shiftedShape (shape : gaussianShape) (m w : Nat) (j : Int) :
    (2 * j ≤ ((m : Int) + 2) * (w : Int) →
      shifted m w (j - 1) ≤ shifted m w j) ∧
    (((m : Int) + 2) * (w : Int) < 2 * j →
      shifted m w j ≤ shifted m w (j - 1)) := by
  obtain ⟨up, down⟩ := shape m w (j - (w : Int))
  rw [show (j - (w : Int)) - 1 = (j - 1) - (w : Int) by omega] at up down
  simp only [shifted, Int.add_mul]
  exact ⟨fun h => up (by omega), fun h => down (by omega)⟩

private theorem twoPascal (m b : Nat) (k : Int) :
    rect (m + 1) (b + 2) k - rect (m + 1) b k =
    shifted m (b + 1) k + shifted m (b + 2) k := by
  simp only [rect, shifted, show b + 1 + 1 = b + 2 by omega]
  omega

private theorem differenceBounded {u v : Profile} (hu : bounded u) (hv : bounded v) :
    bounded (fun k => v k - u k) := by
  obtain ⟨⟨uLo, uBelow⟩, ⟨uHi, uAbove⟩⟩ := hu
  obtain ⟨⟨vLo, vBelow⟩, ⟨vHi, vAbove⟩⟩ := hv
  constructor
  · refine ⟨min uLo vLo, ?_⟩
    intro k hk
    change v k - u k = 0
    simp only [uBelow k (by omega), vBelow k (by omega), Int.sub_self]
  · refine ⟨max uHi vHi, ?_⟩
    intro k hk
    change v k - u k = 0
    simp only [uAbove k (by omega), vAbove k (by omega), Int.sub_self]

private theorem compareEndpoints (shape : gaussianShape) (m b : Nat) {u v : Profile}
    (small : quotient (m + 2) (rect (m + 1) b) u)
    (large : quotient (m + 2) (rect (m + 1) (b + 2)) v) :
    ∀ k, u k ≤ v k := by
  let a : Int := (m : Int) + 2
  let center : Int := a * ((b : Int) + 1)
  let f : Profile := fun k => shifted m (b + 1) k + shifted m (b + 2) k
  let h : Profile := fun k => v k - u k
  have q : quotient (m + 2) f h := by
    refine ⟨differenceBounded small.1 large.1, ?_⟩
    intro j
    have h1 := small.2 j
    have h2 := large.2 j
    have h3 := twoPascal m b j
    have h4 := twoPascal m b (j - 1)
    dsimp only [h, f]
    omega
  have centers : a * ((b : Int) + 2) = center + a := by
    dsimp [center]
    rw [show (b : Int) + 2 = ((b : Int) + 1) + 1 by omega, Int.mul_add, Int.mul_one]
  have stepPos : 0 < a := by
    dsimp [a]
    omega
  have up : ∀ j, 2 * j ≤ center → f (j - 1) ≤ f j := by
    intro j hj
    obtain ⟨u1, _⟩ := shiftedShape shape m (b + 1) j
    obtain ⟨u2, _⟩ := shiftedShape shape m (b + 2) j
    have p := u1 (by simpa [center, a] using hj)
    have p2 : 2 * j ≤ a * ((b : Int) + 2) := by omega
    have r := u2 (by simpa [a] using p2)
    exact Int.add_le_add p r
  have down : ∀ j, center + 2 * ((m + 2 : Nat) : Int) < 2 * j → f j ≤ f (j - 1) := by
    intro j hj
    obtain ⟨_, d1⟩ := shiftedShape shape m (b + 1) j
    obtain ⟨_, d2⟩ := shiftedShape shape m (b + 2) j
    change center + 2 * a < 2 * j at hj
    have p1 : center < 2 * j := by omega
    have p2 : a * ((b : Int) + 2) < 2 * j := by omega
    have u1 := d1 (by simpa [center, a] using p1)
    have u2 := d2 (by simpa [a] using p2)
    exact Int.add_le_add u1 u2
  intro k
  have pos := quotientNonneg (by omega) q center up down k
  dsimp [h] at pos
  omega

/-- The exact registered result, reduced to the two classical inputs above. -/
theorem gapTwo (shape : gaussianShape) (existsQ : endpointPolynomiality) : gapTwoStatement := by
  intro a b ha hb coprimeLo coprimeHi
  cases a with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨p, hp⟩ := existsQ 1 b (by decide) hb coprimeLo
      refine ⟨p, p, hp, ?_, fun k => Int.le_refl (p k)⟩
      have hz : rect 0 (b + 2) = rect 0 b := by
        funext j
        simp only [rect]
      change quotient 1 (rect 0 (b + 2)) p
      rw [hz]
      exact hp
    | succ m =>
      obtain ⟨u, hu⟩ := existsQ (m + 2) b ha hb coprimeLo
      obtain ⟨v, hv⟩ := existsQ (m + 2) (b + 2) ha (by omega) coprimeHi
      exact ⟨u, v, hu, hv, compareEndpoints shape m b hu hv⟩

end RationalCatalan266

#print axioms RationalCatalan266.gapTwo
namespace RationalCatalan266

private theorem rectSupport (m w : Nat) (k : Int)
    (outside : k < 0 ∨ (m : Int) * (w : Int) < k) : rect m w k = 0 := by
  cases m with
  | zero => simp [rect, show k ≠ 0 by simp at outside; omega]
  | succ h =>
    cases w with
    | zero => simp [rect, show k ≠ 0 by simp at outside; omega]
    | succ v =>
      rw [rect]
      have h₁ := rectSupport (h + 1) v k
      have h₂ := rectSupport h (v + 1) (k - ((v + 1 : Nat) : Int))
      rw [h₁, h₂]
      · rfl
      · simp only [Int.natCast_succ, Int.add_mul, Int.one_mul] at outside ⊢
        omega
      · simp only [Int.natCast_succ, Int.mul_add, Int.mul_one] at outside ⊢
        omega
termination_by m + w

private theorem rectBound (m w : Nat) : bounded (rect m w) :=
  ⟨⟨0, fun k hk => rectSupport m w k (.inl hk)⟩,
   ⟨(m : Int) * (w : Int), fun k hk => rectSupport m w k (.inr hk)⟩⟩

private theorem oneRow (w : Nat) (k : Int) :
    rect 1 w k = if 0 ≤ k ∧ k ≤ (w : Int) then 1 else 0 := by
  induction w with
  | zero => simp only [rect]; split <;> split <;> omega
  | succ w ih =>
    rw [rect, ih]
    simp only [rect, Int.natCast_succ]
    split <;> split <;> split <;> omega

private theorem oneCol (m : Nat) (k : Int) :
    rect m 1 k = if 0 ≤ k ∧ k ≤ (m : Int) then 1 else 0 := by
  induction m generalizing k with
  | zero => simp only [rect]; split <;> split <;> omega
  | succ m ih =>
    rw [rect, ih]
    simp only [rect, Int.natCast_succ]
    split <;> split <;> split <;> omega

private theorem otherPascal (h v : Nat) (k : Int) :
    rect (h+1) (v+1) k = rect h (v+1) k + rect (h+1) v (k - (h+1 : Nat)) := by
  cases h with
  | zero =>
    rw [oneRow, oneRow]
    simp only [rect, Int.natCast_succ]
    split <;> split <;> split <;> omega
  | succ m =>
    cases v with
    | zero =>
      rw [oneCol, oneCol]
      simp only [rect, Int.natCast_succ]
      split <;> split <;> split <;> omega
    | succ w =>
      rw [rect, otherPascal (m+1) w k, otherPascal m (w+1) (k - (w+1+1 : Nat))]
      conv => rhs; congr <;> rw [rect]
      have e : k - (w+1+1 : Nat) - (m+1 : Nat) =
          k - (m+1+1 : Nat) - (w+1 : Nat) := by omega
      rw [e]
      omega
termination_by h+v

private theorem rectangleIdentity (a r : Nat) (k : Int) :
    rect a (r+1) k - rect a (r+1) (k - (r+1 : Nat)) =
    rect (a+1) r k - rect (a+1) r (k - (a+1 : Nat)) := by
  have t := otherPascal a r k
  rw [rect] at t
  omega

private def possible (a : Nat) (g : Profile) (s : Nat) : Prop :=
  ∃ p : Profile, bounded p ∧ ∀ k, p k - p (k - (a : Int)) = g k - g (k - (s : Int))

private theorem shiftBound {f : Profile} (b : bounded f) (s : Int) :
    bounded (fun k => f (k - s)) := by
  obtain ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := b
  exact ⟨⟨l+s, fun k h => hl _ (by omega)⟩, ⟨u+s, fun k h => hu _ (by omega)⟩⟩

private theorem possibleSub {a s t : Nat} {g : Profile} (h : s ≤ t)
    (u : possible a g s) (v : possible a g t) : possible a g (t-s) := by
  obtain ⟨p, bp, ep⟩ := u
  obtain ⟨q, bq, eq⟩ := v
  let d : Int := (t-s : Nat)
  refine ⟨fun k => q k - p (k-d), differenceBounded (shiftBound bp d) bq, ?_⟩
  intro k
  have p₁ := ep (k-d)
  have p₂ := eq k
  have e : k - d - (s : Int) = k - (t : Int) := by dsimp [d]; omega
  rw [e, show k - d - (a : Int) = k - (a : Int) - d by omega] at p₁
  change (q k - p (k-d)) - (q (k-a) - p (k-a-d)) = g k - g (k-d)
  omega

private theorem possibleGcd {a : Nat} {g : Profile} (x y : Nat)
    (u : possible a g x) (v : possible a g y) : possible a g (Nat.gcd x y) := by
  by_cases hx : x = 0
  · simpa [hx] using v
  by_cases hy : y = 0
  · simpa [hy] using u
  by_cases h : x ≤ y
  · simpa only [Nat.gcd_sub_self_right h] using
      possibleGcd x (y-x) u (possibleSub h u v)
  · have h' : y ≤ x := by omega
    simpa only [Nat.gcd_sub_self_left h'] using
      possibleGcd (x-y) y (possibleSub h' v u) v
termination_by x+y
decreasing_by all_goals omega

theorem endpoints : endpointPolynomiality := by
  intro a r ha hr cop
  cases a with
  | zero => omega
  | succ x =>
    cases r with
    | zero => omega
    | succ y =>
      let g := rect x (y+1)
      have u : possible (x+1) g (x+1) := ⟨g, rectBound x (y+1), fun _ => rfl⟩
      have v : possible (x+1) g (y+1) :=
        ⟨rect (x+1) y, rectBound (x+1) y, fun k => (rectangleIdentity x y k).symm⟩
      have h := possibleGcd (x+1) (y+1) u v
      rw [cop] at h
      exact h

theorem reflectRect (m w : Nat) (k : Int) :
    rect m w k = rect m w ((m : Int)*(w : Int)-k) := by
  cases m with
  | zero => simp only [rect, Int.natCast_zero, Int.zero_mul]; split <;> split <;> omega
  | succ h =>
    cases w with
    | zero => simp only [rect, Int.natCast_zero, Int.mul_zero]; split <;> split <;> omega
    | succ v =>
      conv => lhs; rw [rect]
      rw [otherPascal, reflectRect (h+1) v k,
        reflectRect h (v+1) (k-(v+1 : Nat))]
      have x : ((h+1 : Nat) : Int)*(v : Int)-k =
          ((h+1 : Nat) : Int)*((v+1 : Nat) : Int)-k-(h+1 : Nat) := by
        simp only [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
      have y : (h : Int)*((v+1 : Nat) : Int)-(k-(v+1 : Nat)) =
          ((h+1 : Nat) : Int)*((v+1 : Nat) : Int)-k := by
        simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
      rw [x,y,Int.add_comm]
termination_by m+w

end RationalCatalan266
namespace RectangleLadder
noncomputable section
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def wordFintype : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := wordFintype n; inferInstanceAs (Fintype (Bool × Word n))
attribute [instance] wordFintype

abbrev V (n : ℕ) := Word n → ℝ
abbrev End (n : ℕ) := V n →ₗ[ℝ] V n

def pop : (n : ℕ) → Word n → ℤ
  | 0, _ => 0
  | n+1, (b,x) => pop n x + if b then 1 else 0

def area : (n : ℕ) → Word n → ℤ
  | 0, _ => 0
  | n+1, (b,x) => area n x + if b then (n : ℤ) - pop n x else 0

def liftOp (n : ℕ) (A : End n) : End (n+1) where
  toFun f z := A (fun r => f (z.1,r)) z.2
  map_add' f g := by
    funext z
    exact congrFun (A.map_add (fun r => f (z.1,r)) (fun r => g (z.1,r))) z.2
  map_smul' c f := by
    funext z
    exact congrFun (A.map_smul c (fun r => f (z.1,r))) z.2

def edge (n : ℕ) (s : Bool) (c : ℝ) : End (n+2) where
  toFun f z := if z.1 = s ∧ z.2.1 = !s then c * f (!s,s,z.2.2) else 0
  map_add' f g := by funext z; dsimp; split <;> ring
  map_smul' t f := by funext z; dsimp; split <;> ring

def op (s : Bool) (c : ℕ → ℝ) : (n : ℕ) → End n
  | 0 => 0
  | 1 => 0
  | n+2 => liftOp (n+1) (op s c (n+1)) + edge n s (c n)

def dot : (n : ℕ) → V n → V n → ℝ
  | 0, f, g => f () * g ()
  | n+1, f, g => dot n (fun x => f (false,x)) (fun x => g (false,x)) +
                  dot n (fun x => f (true,x)) (fun x => g (true,x))

private theorem dotAdd (n : ℕ) (f g h : V n) :
    dot n (fun x => f x + g x) h = dot n f h + dot n g h := by
  induction n with
  | zero => simp [dot,add_mul]
  | succ n ih => simp only [dot, ih]; ring

private theorem dotMul (n : ℕ) (c : ℝ) (f g : V n) :
    dot n (fun x => c*f x) g = c*dot n f g := by
  induction n with
  | zero => simp [dot,mul_assoc]
  | succ n ih => simp only [dot, ih]; ring

private theorem dotZero (n : ℕ) (f : V n) : dot n (fun _ => 0) f = 0 := by
  simpa using dotMul n 0 f f

theorem dotSymm (n : ℕ) (f g : V n) : dot n f g = dot n g f := by
  induction n with
  | zero => simp [dot,mul_comm]
  | succ n ih =>
    unfold dot
    exact congrArg₂ (·+·) (ih _ _) (ih _ _)

private theorem dotAddR (n : ℕ) (f g h : V n) :
    dot n h (fun x => f x + g x) = dot n h f + dot n h g := by
  rw [dotSymm n h, dotAdd, dotSymm n f h, dotSymm n g h]

private theorem dotMulR (n : ℕ) (c : ℝ) (f g : V n) :
    dot n g (fun x => c*f x) = c*dot n g f := by
  rw [dotSymm n g, dotMul, dotSymm n f g]

private theorem dotZeroR (n : ℕ) (f : V n) : dot n f (fun _ => 0) = 0 := by
  rw [dotSymm, dotZero]

theorem dotNN (n : ℕ) (f : V n) : 0 ≤ dot n f f := by
  induction n with
  | zero => exact mul_self_nonneg _
  | succ n ih => exact add_nonneg (ih _) (ih _)

theorem dotDefinite (n : ℕ) (f : V n) (h : dot n f f = 0) : f = 0 := by
  induction n with
  | zero =>
    funext x
    cases x
    change f () * f () = 0 at h
    simpa using (mul_self_eq_zero.mp h)
  | succ n ih =>
    have hh := dotNN n (fun x => f (true,x))
    have hl := dotNN n (fun x => f (false,x))
    unfold dot at h
    have a := ih (fun x => f (false,x)) (by linarith)
    have b := ih (fun x => f (true,x)) (by linarith)
    funext z
    rcases z with ⟨b',r⟩
    cases b' with
    | false => exact congrFun a r
    | true => exact congrFun b r

theorem adj (n : ℕ) (c : ℕ → ℝ) (f g : V n) :
    dot n (op true c n f) g = dot n f (op false c n g) := by
  match n with
  | 0 => simp [op,dot]
  | 1 => simp [op,dot]
  | n+2 =>
    change dot _ (fun x => _ + _) _ = dot _ _ (fun x => _ + _)
    rw [dotAdd,dotAddR]
    apply congrArg₂ (·+·)
    · unfold dot
      exact congrArg₂ (·+·) (adj (n+1) c (fun x => f (false,x)) (fun x => g (false,x)))
        (adj (n+1) c (fun x => f (true,x)) (fun x => g (true,x)))
    · simp [edge,dot,dotZero,dotZeroR,dotMul,dotMulR]

private theorem opScalar (n : ℕ) (A : End n) (t : ℝ) (f : V n) (z : Word n) :
    A (fun x => t*f x) z = t*A f z := congrFun (A.map_smul t f) z

private theorem opZero (n : ℕ) (A : End n) (z : Word n) :
    A (fun _ => 0) z = 0 := congrFun A.map_zero z

private theorem mixed (n : ℕ) (s : Bool) (c : ℕ → ℝ) (r : ℝ) (f : V (n+2))
    (z : Word (n+2)) :
    liftOp (n+1) (op (!s) c (n+1)) (edge n s r f) z =
    edge n s r (liftOp (n+1) (op (!s) c (n+1)) f) z := by
  cases n with
  | zero => cases s <;> rcases z with ⟨a,b,z⟩ <;> cases a <;> cases b <;> simp [liftOp,op,edge]
  | succ n =>
    rcases z with ⟨a,b,t,z⟩
    cases s <;> cases a <;> cases b <;> cases t <;>
      simp [liftOp, op, edge, opZero, opScalar]

def energy (c : ℕ → ℝ) : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, (b,t,z) => energy c (n+1) (t,z) +
      c n ^ 2 * ((if t then 1 else 0) - (if b then 1 else 0))

private theorem localDiag (n : ℕ) (r : ℝ) (f : V (n+2)) (z : Word (n+2)) :
    edge n false r (edge n true r f) z - edge n true r (edge n false r f) z =
      r^2 * ((if z.2.1 then 1 else 0) - (if z.1 then 1 else 0)) * f z := by
  rcases z with ⟨a,b,z⟩
  cases a <;> cases b <;> simp [edge] <;> ring

theorem commutator (n : ℕ) (c : ℕ → ℝ) (f : V n) (z : Word n) :
    op false c n (op true c n f) z - op true c n (op false c n f) z = energy c n z * f z := by
  match n with
  | 0 => simp [op,energy]
  | 1 => simp [op,energy]
  | n+2 =>
    have h := commutator (n+1) c (fun x => f (z.1,x)) z.2
    change liftOp (n+1) (op false c (n+1)) (liftOp (n+1) (op true c (n+1)) f) z -
      liftOp (n+1) (op true c (n+1)) (liftOp (n+1) (op false c (n+1)) f) z =
      energy c (n+1) z.2 * f z at h
    have mix₁ := mixed n true c (c n) f z
    have mix₂ := mixed n false c (c n) f z
    have dg := localDiag n (c n) f z
    simp only [Bool.not_true, Bool.not_false] at mix₁ mix₂
    have en : energy c (n+2) z = energy c (n+1) z.2 + c n^2 *
        ((if z.2.1 then 1 else 0)-(if z.1 then 1 else 0)) := by rcases z with ⟨a,b,z⟩; rfl
    simp only [op, LinearMap.add_apply, map_add, Pi.add_apply, en, add_mul]
    linarith only [h, mix₁, mix₂, dg]

def weight (N i : ℕ) : ℝ := Real.sqrt (((i : ℝ)+1)*((N : ℝ)-1-i))

private theorem weightSq (N i : ℕ) (h : i+1 ≤ N) :
    weight N i ^ 2 = ((i : ℝ)+1)*((N : ℝ)-1-i) := by
  apply Real.sq_sqrt
  have h' : (i : ℝ) + 1 ≤ N := by exact_mod_cast h
  exact mul_nonneg (by positivity) (by linarith)

private theorem energyTrunc (N n : ℕ) (hn : n+1 ≤ N) (z : Word (n+1)) :
    energy (weight N) (n+1) z =
      (pop (n+1) z : ℝ)*((N : ℝ) - pop (n+1) z) - 2*area (n+1) z -
      (if z.1 then weight N n ^ 2 else 0) := by
  induction n with
  | zero =>
    rcases z with ⟨x,z⟩
    cases x <;> simp [pop,area,energy,weightSq N 0 (by omega)]
  | succ n ih =>
    rcases z with ⟨x,y,z⟩
    have e := ih (by omega) (y,z)
    cases x <;> cases y <;>
      simp only [energy, pop, area, Bool.false_eq_true, if_false, if_true,
        Nat.cast_succ,Int.cast_add,Int.cast_natCast,Int.cast_sub,Int.cast_one,Int.cast_zero,
        weightSq N n (by omega), weightSq N (n+1) (by omega)] at e ⊢ <;>
      push_cast at * <;> linarith only [e]

theorem energyFull (n : ℕ) (z : Word n) :
    energy (weight n) n z = (pop n z : ℝ)*((n : ℝ)-pop n z) - 2*area n z := by
  cases n with
  | zero => simp [pop,area,energy]
  | succ n =>
    rw [energyTrunc (n+1) n (by omega) z, weightSq (n+1) n (by omega)]
    simp

theorem predecessor (n : ℕ) (c : ℕ → ℝ) (f : V n) (z : Word n) (h : op true c n f z ≠ 0) :
    ∃ x : Word n, pop n x = pop n z ∧ area n x + 1 = area n z ∧ f x ≠ 0 := by
  match n with
  | 0 => simp [op] at h
  | 1 => simp [op] at h
  | n+2 =>
    rcases z with ⟨t,b,z⟩
    by_cases hi : op true c (n+1) (fun x => f (t,x)) (b,z) = 0
    · change op true c (n+1) (fun x => f (t,x)) (b,z) + edge n true (c n) f (t,b,z) ≠ 0 at h
      rw [hi,zero_add] at h
      cases t <;> cases b <;> simp [edge] at h
      refine ⟨(false,true,z), ?_, ?_, h.2⟩ <;> simp [pop,area]
      omega
    · obtain ⟨v, e, a, hv⟩ := predecessor (n+1) c (fun x => f (t,x)) (b,z) hi
      refine ⟨(t,v), ?_, ?_, hv⟩ <;> cases t <;>
        simp only [pop,area,Bool.false_eq_true,if_false,if_true] at * <;> omega

def pureLevel (n : ℕ) (m j : ℤ) (f : V n) : Prop :=
  ∀ z, f z ≠ 0 → pop n z = m ∧ area n z = j

theorem pureUp (n : ℕ) (c : ℕ → ℝ) (m j : ℤ) (f : V n) (h : pureLevel n m j f) :
    pureLevel n m (j+1) (op true c n f) := by
  intro z hz
  obtain ⟨x,p,a,hn⟩ := predecessor n c f z hz
  obtain ⟨pm,pj⟩ := h x hn
  exact ⟨by omega,by omega⟩

theorem injectAt (n : ℕ) (m j : ℤ) (f : V n) (pure' : pureLevel n m j f)
    (low : 2*j < m*((n : ℤ)-m)) (zero : op true (weight n) n f = 0) : f = 0 := by
  let L : ℝ := (m : ℝ)*((n : ℝ)-m)-2*j
  have pos : 0<L := by
    have : 2*(j : ℝ) < (m : ℝ)*((n : ℝ)-m) := by exact_mod_cast low
    dsimp [L]; linarith
  have eq : op true (weight n) n (op false (weight n) n f) = fun x => (-L)*f x := by
    funext x
    have h := commutator n (weight n) f x
    rw [zero, map_zero, Pi.zero_apply, zero_sub,energyFull] at h
    by_cases hn : f x = 0
    · rw [hn,mul_zero] at h ⊢; linarith
    · obtain ⟨p,a⟩ := pure' x hn
      rw [p,a] at h
      dsimp [L]; linarith only [h]
  have e := adj n (weight n) (op false (weight n) n f) f
  rw [eq,dotMul] at e
  have hn := dotNN n (op false (weight n) n f)
  have hp := dotNN n f
  apply dotDefinite n f
  by_contra ne
  have hp' : 0 < dot n f f := lt_of_le_of_ne hp (Ne.symm ne)
  linarith only [e,hn,mul_pos pos hp']

abbrev Level (n : ℕ) (m j : ℤ) := {x : Word n // pop n x=m ∧ area n x=j}

def extend (n : ℕ) (m j : ℤ) : (Level n m j → ℝ) →ₗ[ℝ] V n where
  toFun f x := if h : pop n x=m ∧ area n x=j then f ⟨x,h⟩ else 0
  map_add' f g := by funext x; by_cases h : pop n x=m ∧ area n x=j <;> simp [h]
  map_smul' c f := by funext x; by_cases h : pop n x=m ∧ area n x=j <;> simp [h]

def gradeUp (n : ℕ) (m j : ℤ) : (Level n m j → ℝ) →ₗ[ℝ] (Level n m (j+1) → ℝ) where
  toFun f x := op true (weight n) n (extend n m j f) x.1
  map_add' f g := by funext x; simp
  map_smul' c f := by funext x; simp

theorem cardUp (n : ℕ) (m j : ℤ) (h : 2*j < m*((n : ℤ)-m)) :
    Fintype.card (Level n m j) ≤ Fintype.card (Level n m (j+1)) := by
  have inj : Function.Injective (gradeUp n m j) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    have p : pureLevel n m j (extend n m j f) := by
      intro z hz
      by_contra hn
      simp [extend, hn] at hz
    have pu := pureUp n (weight n) m j _ p
    have zero : op true (weight n) n (extend n m j f) = 0 := by
      funext x
      by_cases hx : pop n x=m ∧ area n x=j+1
      · exact congrFun hf ⟨x,hx⟩
      · exact not_not.mp (fun hn => hx (pu x hn))
    have z := injectAt n m j _ p h zero
    funext x
    have e := congrFun z x.val
    simpa [extend,x.property] using e
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

def levelSplit (n : ℕ) (m j : ℤ) : Level (n+1) m j ≃
    (Level n m j ⊕ Level n (m-1) (j-((n : ℤ)-(m-1)))) where
  toFun := by
    rintro ⟨⟨b,z⟩,p,a⟩
    cases b with
    | false => exact .inl ⟨z,by simpa [pop] using p,by simpa [area] using a⟩
    | true =>
      simp [pop] at p
      simp [area] at a
      exact .inr ⟨z,by omega,by omega⟩
  invFun := by
    rintro (⟨z,p,a⟩ | ⟨z,p,a⟩)
    · exact ⟨(false,z),by simp [pop,p],by simp [area,a]⟩
    · refine ⟨(true,z), ?_, ?_⟩
      · simp [pop,p]
      · simp only [area,if_true]; omega
  left_inv := by rintro ⟨⟨b,z⟩,p,a⟩; cases b <;> rfl
  right_inv := by rintro (⟨z,p,a⟩ | ⟨z,p,a⟩) <;> rfl

def cards (n : ℕ) (m j : ℤ) : ℤ := Fintype.card (Level n m j)

theorem cardsStep (n : ℕ) (m j : ℤ) :
    cards (n+1) m j = cards n m j + cards n (m-1) (j-((n : ℤ)-(m-1))) := by
  have h := Fintype.card_congr (levelSplit n m j)
  rw [Fintype.card_sum] at h
  unfold cards
  exact_mod_cast h

private theorem popBound (n : ℕ) (z : Word n) : 0 ≤ pop n z ∧ pop n z ≤ (n : ℤ) := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rcases z with ⟨b,z⟩
    have h := ih z
    cases b <;> simp [pop] <;> omega

private theorem outside (n : ℕ) (m j : ℤ) (h : m<0 ∨ (n : ℤ)<m) : cards n m j=0 := by
  haveI : IsEmpty (Level n m j) := ⟨fun ⟨z,p,_⟩ => by have := popBound n z; omega⟩
  simp [cards]

private theorem cardsUnit (j : ℤ) : cards 0 0 j = if j=0 then 1 else 0 := by
  by_cases h : j=0
  · subst j
    letI : Unique (Level 0 0 0) :=
      {default := ⟨(),by simp [pop,area]⟩, uniq := fun ⟨x,h⟩ => by cases x; rfl}
    simp [cards]
  · haveI : IsEmpty (Level 0 0 j) := ⟨fun ⟨z,_,a⟩ => h (by simpa [area] using a.symm)⟩
    simp [cards,h]

private theorem emptyRank (n : ℕ) (j : ℤ) : cards n 0 j = if j=0 then 1 else 0 := by
  induction n with
  | zero => exact cardsUnit j
  | succ n ih => rw [cardsStep, outside n (0-1) _ (by omega), add_zero, ih]

private theorem fullRank (n : ℕ) (j : ℤ) : cards n n j = if j=0 then 1 else 0 := by
  induction n with
  | zero => exact cardsUnit j
  | succ n ih =>
    rw [cardsStep, outside n (n+1 : ℕ) _ (by omega)]
    simpa using ih

theorem cardsRect (m w : ℕ) (j : ℤ) : cards (m+w) m j = RationalCatalan266.rect m w j := by
  cases m with
  | zero => simpa [RationalCatalan266.rect] using emptyRank w j
  | succ h =>
    cases w with
    | zero => simpa [RationalCatalan266.rect] using fullRank (h+1) j
    | succ v =>
      rw [Nat.add_succ (h+1) v,cardsStep,RationalCatalan266.rect,cardsRect (h+1) v j]
      congr 1
      have e : h+1+v = h+(v+1) := by omega
      have a : ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) := by omega
      have b : ((h+1+v : ℕ) : ℤ)-(h : ℤ) = (v+1 : ℕ) := by omega
      rw [a,b,e,cardsRect h (v+1)]
termination_by m+w

end
end RectangleLadder

namespace RationalCatalan266
open RectangleLadder

theorem gaussian : gaussianShape := by
  intro m w j
  have rise (i : ℤ) (h : 2*i ≤ (m : ℤ)*w+1) : rect m w (i-1) ≤ rect m w i := by
    have h' : 2*(i-1) < (m : ℤ)*((m+w : ℕ)- (m : ℤ)) := by
      push_cast
      rw [add_sub_cancel_left]
      omega
    have up := cardUp (m+w) m (i-1) h'
    have c : cards (m+w) m (i-1) ≤ cards (m+w) m (i-1+1) := by
      unfold cards
      exact_mod_cast up
    simpa only [cardsRect,sub_add_cancel] using c
  refine ⟨fun h => rise j (by omega), fun h => ?_⟩
  rw [reflectRect m w j, reflectRect m w (j-1)]
  have u := rise ((m : ℤ)*w-(j-1)) (by omega)
  have e : (m : ℤ)*w-(j-1)-1 = (m : ℤ)*w-j := by omega
  rwa [e] at u

theorem gapTwoUnconditional : gapTwoStatement := gapTwo gaussian endpoints

private theorem segmentMono (m b d : Nat) (i j : Int)
    (h : ∀ w, b < w → w ≤ b+d → shifted m w i ≤ shifted m w j) :
    rect (m+1) (b+d) i - rect (m+1) b i ≤ rect (m+1) (b+d) j - rect (m+1) b j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := ih (fun w hw hl => h w hw (by omega))
    have h₂ := h (b+d+1) (by omega) (by omega)
    have e (k : Int) : rect (m+1) (b+(d+1)) k =
        rect (m+1) (b+d) k + shifted m (b+d+1) k := by rw [Nat.add_succ b d, rect]; rfl
    rw [e, e]
    omega

private theorem compareShort (m b d : Nat) (hd : d ≤ 3)
    {p q : Profile} (hp : quotient (m+2) (rect (m+1) b) p)
    (hq : quotient (m+2) (rect (m+1) (b+d)) q) : ∀ k, p k ≤ q k := by
  let f : Profile := fun k => rect (m+1) (b+d) k - rect (m+1) b k
  have quot : quotient (m+2) f (fun k => q k - p k) := by
    refine ⟨differenceBounded hp.1 hq.1, ?_⟩
    intro k
    have h₁ := hp.2 k
    have h₂ := hq.2 k
    dsimp only [f]
    omega
  let a : Int := (m : Int)+2
  let lo : Int := a*((b : Int)+1)
  have a0 : 0 ≤ a := by dsimp [a]; omega
  have u : ∀ j, 2*j ≤ lo → f (j-1) ≤ f j := by
    intro j hj
    apply segmentMono
    intro w hw hl
    exact (shiftedShape gaussian m w j).1
      (Int.le_trans hj (Int.mul_le_mul_of_nonneg_left (by omega) a0))
  have v : ∀ j, lo+2*(m+2 : Nat) < 2*j → f j ≤ f (j-1) := by
    intro j hj
    apply segmentMono
    intro w hw hl
    have hh : (w : Int) ≤ (b : Int)+1+2 := by omega
    have h₂ := Int.mul_le_mul_of_nonneg_left hh a0
    rw [Int.mul_add] at h₂
    change lo + 2*a < 2*j at hj
    exact (shiftedShape gaussian m w j).2 (by change a*(w : Int) < 2*j; dsimp [lo] at hj; omega)
  intro k
  have hk := quotientNonneg (a := m+2) (by omega) quot lo u v k
  omega

def gapAt (a b d : Nat) : Prop :=
  ∃ p q : Profile, quotient a (rect (a-1) b) p ∧
    quotient a (rect (a-1) (b+d)) q ∧ ∀ k, p k ≤ q k

theorem shortGaps (a b d : Nat) (ha : 0<a) (hb : 0<b) (hd : d≤3)
    (h₁ : Nat.gcd a b = 1) (h₂ : Nat.gcd a (b+d) = 1) : gapAt a b d := by
  obtain ⟨p, hp⟩ := endpoints a b ha hb h₁
  obtain ⟨q, hq⟩ := endpoints a (b+d) ha (by omega) h₂
  match a with
  | 0 => omega
  | 1 =>
    refine ⟨p, p, hp, ?_, fun _ => Int.le_refl _⟩
    have e : rect 0 (b+d) = rect 0 b := by funext k; simp [rect]
    change quotient 1 (rect 0 (b+d)) p
    exact e ▸ hp
  | m+2 => exact ⟨p, q, hp, hq, compareShort m b d hd hp hq⟩
end RationalCatalan266

namespace RationalCatalan266
open Polynomial

noncomputable def qRect : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, w+1 => qRect (m+1) w + X^(w+1)*qRect m (w+1)
termination_by m w => m+w

noncomputable def qInt (a : ℕ) : ℤ[X] := ∑ i ∈ Finset.range a, X^i
noncomputable def catalanPoly (a b : ℕ) : ℤ[X] := qRect (a-1) b /ₘ qInt a

private theorem coeffShift (P : ℤ[X]) (p : Profile) (pos : ∀ n : ℕ, P.coeff n = p n)
    (neg : ∀ k < 0, p k=0) (s n : ℕ) :
    (X^s*P).coeff n = p ((n : ℤ)-s) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [pos]; congr 1; omega
  · exact (neg _ (by omega)).symm

theorem coeffRect (m w n : ℕ) : (qRect m w).coeff n = rect m w n := by
  cases m with
  | zero => simp [qRect,rect,coeff_one]
  | succ h =>
    cases w with
    | zero => simp [qRect,rect,coeff_one]
    | succ v =>
      rw [qRect,rect,coeff_add,coeffRect (h+1) v,
        coeffShift _ _ (coeffRect h (v+1)) (fun k hk => rectSupport h (v+1) k (.inl hk))]
termination_by m+w

private theorem vanishBelow (a : ℕ) (p : Profile) (lo : ℤ) (ha : 0<a)
    (hlo : ∀ j < lo, p j=0) (step : ∀ j < 0, p j=p (j-(a : ℤ)))
    (k : ℤ) (hk : k<0) : p k=0 := by
  by_cases h : k<lo
  · exact hlo k h
  · rw [step k hk]
    exact vanishBelow a p lo ha hlo step (k-a) (by omega)
termination_by (k-lo+1).toNat
decreasing_by omega

private noncomputable def pack {R : Type} [Semiring R] (n : ℕ) (f : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range n, monomial i (f i)

private theorem coeffPack {R : Type} [Semiring R] (n k : ℕ) (f : ℕ → R) :
    (pack n f).coeff k = if k<n then f k else 0 := by
  simp [pack,finset_sum_coeff,coeff_monomial]

private theorem polyOfQuot (a m w : ℕ) (p : Profile) (ha : 0<a)
    (hp : quotient a (rect m w) p) :
    ∃ P : ℤ[X], qInt a*P = qRect m w ∧ ∀ n : ℕ, P.coeff n = p n := by
  obtain ⟨⟨lo,hlo⟩,⟨hi,hhi⟩⟩ := hp.1
  have neg : ∀ k < 0, p k=0 := by
    apply vanishBelow a p lo ha hlo
    intro k hk
    have h := hp.2 k
    rw [rectSupport m w k (.inl hk), rectSupport m w (k-1) (.inl (by omega))] at h
    omega
  let P : ℤ[X] := pack (hi.toNat+1) (fun n => p n)
  have pc (n : ℕ) : P.coeff n = p n := by
    rw [show P = pack (hi.toNat+1) (fun n => p n) by rfl, coeffPack]
    split_ifs with h
    · rfl
    · exact (hhi n (by omega)).symm
  refine ⟨P, ?_, pc⟩
  have id : (1-X^a)*P = (1-X)*qRect m w := by
    ext n
    simp only [sub_mul,one_mul,coeff_sub,pc,coeffRect]
    have t := coeffShift (qRect m w) (rect m w) (coeffRect m w)
      (fun k hk => rectSupport m w k (.inl hk)) 1 n
    rw [pow_one] at t
    rw [t,coeffShift P p pc neg]
    exact hp.2 n
  have nz : (1-X : ℤ[X]) ≠ 0 := by
    intro h
    have e := congrArg (fun P : ℤ[X] => P.coeff 0) h
    simp at e
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,show (1-X)*qInt a = 1-X^a by exact mul_neg_geom_sum _ _]
  exact id

private theorem catOfQuot {a w : ℕ} (ha : 0<a) {p : Profile}
    (h : quotient a (rect (a-1) w) p) :
    qInt a*catalanPoly a w = qRect (a-1) w ∧ ∀ n : ℕ, (catalanPoly a w).coeff n=p n := by
  obtain ⟨P,hP,pc⟩ := polyOfQuot a _ _ p ha h
  have eq : catalanPoly a w = P := by
    unfold catalanPoly
    rw [← hP]
    exact mul_divByMonic_cancel_left (q := qInt a) P (monic_geom_sum_X (by omega))
  rw [eq]
  exact ⟨hP,pc⟩

theorem catalan_exact (a b : ℕ) (ha : 0<a) (hb : 0<b) (h : Nat.gcd a b=1) :
    qInt a*catalanPoly a b = qRect (a-1) b := by
  obtain ⟨p,hp⟩ := endpoints a b ha hb h
  exact (catOfQuot ha hp).1

private theorem liftNatPoly (P : ℤ[X]) (h : ∀ n, 0≤P.coeff n) :
    ∃ D : ℕ[X], D.map (Nat.castRingHom ℤ) = P := by
  refine ⟨pack (P.natDegree+1) (fun n => (P.coeff n).toNat), ?_⟩
  ext n
  rw [coeff_map,coeffPack]
  by_cases hn : n < P.natDegree+1
  · simp [hn,Int.toNat_of_nonneg (h n)]
  · simp [hn,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n)]

theorem catalan_shortGaps (a b d : ℕ) (ha : 0<a) (hb : 0<b) (hd : d≤3)
    (h₁ : Nat.gcd a b=1) (h₂ : Nat.gcd a (b+d)=1) :
    ∃ D : ℕ[X], D.map (Nat.castRingHom ℤ) = catalanPoly a (b+d) - catalanPoly a b := by
  obtain ⟨p,q,hp,hq,le⟩ := shortGaps a b d ha hb hd h₁ h₂
  apply liftNatPoly
  intro n
  rw [coeff_sub, (catOfQuot ha hq).2, (catOfQuot ha hp).2]
  exact sub_nonneg.mpr (le n)

end RationalCatalan266

namespace RationalCatalan266
open Polynomial

def between (a b c : ℕ) : Prop :=
  ∃ D : ℕ[X], D.map (Nat.castRingHom ℤ) = catalanPoly a c - catalanPoly a b

private theorem withinThree (a b c : ℕ) (ha : 0<a) (hb : 0<b) (h : b≤c) (ht : c≤b+3)
    (h₁ : Nat.Coprime a b) (h₂ : Nat.Coprime a c) : between a b c := by
  have e : b+(c-b) = c := by omega
  simpa only [between,e] using
    catalan_shortGaps a b (c-b) ha hb (by omega) h₁ (by rw [e]; exact h₂)

theorem chain (a : ℕ) (ha : 0<a)
    (cover : ∀ b : ℕ, ∃ x, b<x ∧ x≤b+3 ∧ Nat.Coprime a x)
    (b c : ℕ) (hb : 0<b) (hbc : b≤c) (lo : Nat.Coprime a b) (hi : Nat.Coprime a c) :
    between a b c := by
  by_cases ht : c≤b+3
  · exact withinThree a b c ha hb hbc ht lo hi
  · obtain ⟨x,hx,htx,hg⟩ := cover b
    obtain ⟨P,hP⟩ := withinThree a b x ha hb (by omega) htx lo hg
    obtain ⟨Q,hQ⟩ := chain a ha cover x c (by omega) (by omega) hg hi
    refine ⟨P+Q, ?_⟩
    rw [Polynomial.map_add,hP,hQ]
    ring
termination_by c-b
decreasing_by omega

private theorem separated {p x y : ℕ} (h : x<y) (d : y-x<p)
    (hx : p∣x) (hy : p∣y) : False := by
  have := Nat.le_of_dvd (by omega : 0<y-x) (Nat.dvd_sub hy hx)
  omega

theorem primePower (p e b c : ℕ) (hp : Nat.Prime p) (hb : 0<b) (hbc : b≤c)
    (lo : Nat.Coprime (p^e) b) (hi : Nat.Coprime (p^e) c) : between (p^e) b c := by
  apply chain (p^e) (pow_pos hp.pos e) _ b c hb hbc lo hi
  intro k
  have hp₂ := hp.two_le
  by_cases h : p∣k+1
  · have h' : ¬p∣k+2 := separated (by omega) (by omega) h
    exact ⟨k+2,by omega,by omega,(hp.coprime_iff_not_dvd.mpr h').pow_left e⟩
  · exact ⟨k+1,by omega,by omega,(hp.coprime_iff_not_dvd.mpr h).pow_left e⟩

theorem twoOddPrimes (p q e f b c : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (op : 2<p) (oq : 2<q) (hb : 0<b) (hbc : b≤c)
    (lo : Nat.Coprime (p^e*q^f) b) (hi : Nat.Coprime (p^e*q^f) c) :
    between (p^e*q^f) b c := by
  apply chain _ (Nat.mul_pos (pow_pos hp.pos e) (pow_pos hq.pos f)) _ b c hb hbc lo hi
  intro k
  have useAt (x : ℕ) (a : k<x) (b : x≤k+3) (u : ¬p∣x) (v : ¬q∣x) :
      ∃ x, k<x ∧ x≤k+3 ∧ Nat.Coprime (p^e*q^f) x :=
    ⟨x,a,b,Nat.coprime_mul_iff_left.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr u).pow_left e,(hq.coprime_iff_not_dvd.mpr v).pow_left f⟩⟩
  by_cases u : p∣k+1
  · by_cases v : q∣k+2
    · exact useAt (k+3) (by omega) (by omega) (separated (by omega) (by omega) u)
        (separated (by omega) (by omega) v)
    · exact useAt (k+2) (by omega) (by omega) (separated (by omega) (by omega) u) v
  · by_cases v : q∣k+1
    · by_cases t : p∣k+2
      · exact useAt (k+3) (by omega) (by omega) (separated (by omega) (by omega) t)
          (separated (by omega) (by omega) v)
      · exact useAt (k+2) (by omega) (by omega) t (separated (by omega) (by omega) v)
    · exact useAt (k+1) (by omega) (by omega) u v
end RationalCatalan266

#print axioms RationalCatalan266.endpoints
#print axioms RationalCatalan266.gaussian
#print axioms RationalCatalan266.gapTwoUnconditional
#print axioms RationalCatalan266.shortGaps
#print axioms RationalCatalan266.catalan_exact
#print axioms RationalCatalan266.catalan_shortGaps
#print axioms RationalCatalan266.primePower
#print axioms RationalCatalan266.twoOddPrimes
