import Init.Data.Rat

namespace Gap1007
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def gSum (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => gSum t n + (-1 : Rat)^n * (2*(n+1) : Nat) *
      t^(2*n+3) / (fac (2*n+3) : Rat)

def r : Rat := 449/100
def s : Rat := 2247/500
def d : Rat := 43/2000

set_option maxRecDepth 10000 in
theorem comparisons :
    (1/100 : Rat) < gSum r 8 ∧ gSum s 9 < -(1/1000 : Rat) ∧
    (1+s^2)*(8*d+2)^2 < 100 ∧ s*d/2 < 1/20 ∧
    (1/100000 : Rat) < 5*r^2*d^3/96*(1-1/8000) := by decide +kernel
end Gap1007
#print axioms Gap1007.comparisons
