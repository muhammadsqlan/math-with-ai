import Init

namespace Pennies552
def split (w0 w1 : Nat) (f : Bool → Nat) : Nat := w0 * f false + w1 * f true

def mass (want : Bool) : Nat :=
  split 7 13 fun a => split 7 13 fun b => split 7 13 fun c =>
  split 2197 2254 fun p => split 1 1 fun q => split 1 1 fun r =>
    if [a && c, a && b, b && c, p, p, q, q, r, r].all (· == want)
    then 1 else 0

def total : Nat := 20^3 * 4451 * 2^2

theorem counts : mass true = 4952038 ∧ mass false = 4952038 ∧ total = 142432000 := by
  decide +kernel

open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem comparison (x : R) (hx : 0 < x) (hx' : x < 1)
    (root : x^3 - 3*x + 1 = 0) :
    71216000 * (1-x)^3 < 8 * 2476019 := by
  have sq := OrderedRing.mul_lt_mul_of_pos_right hx' hx
  have pos : 0 < 3*(239:R)^2 - 239^2*x^2 - 83*239*x - 83^2 := by
    grind only
  have ident : (239*x-83)*(3*239^2 - 239^2*x^2 - 83*239*x - 83^2) = 577 := by
    grind only
  have sep : 83 < 239*x := by
    by_cases h : 83 < 239*x
    · exact h
    · have hn : 239*x-83 ≤ 0 := by grind only
      have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hn (Std.le_of_lt pos)
      grind only
  let y : R := 239*(1-x)
  have yl : 0 < y := by dsimp [y]; grind only
  have yu : 0 < 156-y := by dsimp [y]; grind only
  have ys := OrderedRing.sq_nonneg (a := y)
  have factor : 0 < 156^2 + 156*y + y^2 := by grind only
  have prod := OrderedRing.mul_pos yu factor
  have cube : y^3 < 156^3 := by grind only
  change (239*(1-x))^3 < 156^3 at cube
  grind only

attribute [local instance] Semiring.natCast

theorem finite_witness (x : R) (h₀ : 0 < x) (h₁ : x < 1)
    (root : x^3 - 3*x + 1 = 0) (want : Bool) :
    (1-x)^3/8 < (mass want : R)/(total : R) := by
  obtain ⟨hh, ht, hw⟩ := counts
  have hg := comparison x h₀ h₁ root
  cases want <;> simp only [hh, ht, hw] <;> grind

#print axioms finite_witness
#print axioms counts
#print axioms comparison
end Pennies552
