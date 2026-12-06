import Std

namespace Chat507
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLT R]

def mix (p x y : R) : R := (1-p)*x + p*y
def best (v : R) : R := if v < 1-v then 1-v else v

-- Index t means there are t+1 future trials. The two entries are
-- keep values after a current 0 and after a current 1, respectively.
def keep (a b : R) : Nat → R × R
  | 0 => (a,b)
  | t+1 =>
    let v := keep a b t
    (mix a v.1 (best v.2), mix b v.1 (best v.2))

-- Conditional success probability at lag t+1 after a current 1.
def marginal (a b : R) : Nat → R
  | 0 => b
  | t+1 => mix (marginal a b t) a b

def allLow (a b : R) : Nat → Prop
  | 0 => 2*b < 1
  | t+1 => allLow a b t ∧ 2*marginal a b (t+1) < 1

def strictError (a b : R) (t : Nat) : Prop :=
  let v := (keep a b t).2
  (allLow a b t ∧ 1-v < v) ∨ (¬allLow a b t ∧ v < 1-v)

theorem one_good (a b : R) : ¬strictError a b 0 := by
  simp [strictError, allLow, keep] <;> grind

theorem two_exact (a b : R) (hb : 0 < b) :
    strictError a b 1 ↔
      2*((1-b)*a+b*b) < 1 ∧
      (1 ≤ 2*b ∨ 1 < 2*((1-b)*(a+b))) := by
  by_cases h : b < 1-b
  · have hh : b*b < b*(1-b) := OrderedRing.mul_lt_mul_of_pos_left h hb
    simp [strictError, allLow, marginal, keep, mix, best, h] <;> grind
  · simp [strictError, allLow, marginal, keep, mix, best, h] <;> grind

theorem witness :
    let a : Rat := 1/2
    let b : Rat := 1/4
    marginal a b 0 = 1/4 ∧ marginal a b 1 = 7/16 ∧
    (keep a b 1).2 = 9/16 ∧ 1-(keep a b 1).2 = 7/16 := by
  have h : (1/4 : Rat) < 1-1/4 := by grind
  simp [marginal, keep, best, mix, h] <;> grind

theorem strict_failure : strictError (1/2 : Rat) (1/4) 1 := by
  apply (two_exact _ _ (by grind)).mpr
  grind

#print axioms one_good
#print axioms two_exact
#print axioms witness
#print axioms strict_failure

end Chat507
