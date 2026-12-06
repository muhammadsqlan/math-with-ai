import Std
namespace Voter593
inductive Opinion | best | second | third deriving DecidableEq
open Opinion
abbrev State := Opinion × Opinion × Opinion
def rate : Opinion → Rat
  | best => 1
  | second => 9
  | third => 10
def step (f : State → Rat) : State → Rat
  | (a,b,c) =>
    (rate a * (f (b,b,c) + f (c,b,c)) +
     rate b * (f (a,a,c) + f (a,c,c)) +
     rate c * (f (a,b,a) + f (a,b,b))) /
    (2 * (rate a + rate b + rate c))
def hit : Nat → State → Rat
  | 0, (a,b,c) => if a = b ∧ b = c ∧ a ≠ best then 1 else 0
  | n+1, s => step (hit n) s
def start : State := (best,second,third)
def printedBound : Rat := (27 - 1) / (9 ^ 3 - 1)
theorem powerIdentity : (27 : Nat)^2 = 9^3 := by decide
theorem boundEq : printedBound = 1/28 := by decide +kernel
theorem twoUpdates : hit 2 start = 2503/61712 := by decide +kernel
theorem refutation : printedBound < hit 2 start := by decide +kernel
#print axioms refutation
end Voter593
