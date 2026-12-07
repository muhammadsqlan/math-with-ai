import Init

namespace Planar172

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => choose m k + choose m (k + 1)

def site (a : Nat) : Nat → Nat → Nat → Bool
  | 0, i, j => a.testBit ((i+j)*(i+j+1)/2 + i)
  | t+1, i, j =>
    if site a t i (j+1) then site a t (i+1) j else site a t i j

def block (n a : Nat) : Nat :=
  4 * (site a n 0 1).toNat + 2 * (site a n 0 0).toNat + (site a n 1 0).toNat

def area (n : Nat) := (n+2)*(n+3)/2

def count (n b : Nat) :=
  (List.range (2 ^ area n)).countP (fun a => block n a == b)

def weight (n b : Nat) :=
  let c := choose (2*n+2) (n+1)
  if b.testBit 1 == b.testBit 0 then 4^(n+1) - c else c

def Claim : Prop := ∀ (n : Nat) (b : Fin 8),
  4^(n+2) * count n b.val = 2^(area n) * weight n b.val

end Planar172
