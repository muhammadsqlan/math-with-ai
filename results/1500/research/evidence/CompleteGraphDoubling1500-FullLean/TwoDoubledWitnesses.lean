import Std

namespace TwoDoubledWitnesses

def witness : Nat → List (Nat × Nat × Nat)
  | 6 => [(0,1,2), (0,3,1), (0,4,1), (0,5,1), (1,2,2), (1,4,1), (1,5,1), (2,5,1), (4,5,1)]
  | 7 => [(0,1,2), (0,2,1), (0,3,1), (0,5,1), (1,2,2), (1,3,1), (1,4,1), (1,6,1), (2,6,1), (3,4,1), (3,6,1)]
  | 8 => [(0,1,2), (0,2,1), (0,3,1), (0,5,1), (0,6,1), (0,7,1), (1,2,2), (1,5,1), (1,6,1), (2,3,1), (2,5,1), (5,6,1)]
  | 9 => [(0,1,2), (0,4,1), (0,5,1), (0,7,1), (1,2,2), (1,4,1), (1,5,1), (1,6,1), (1,7,1), (2,3,1), (2,4,1), (2,5,1), (2,6,1), (3,4,1), (3,7,1), (4,6,1), (4,7,1), (4,8,1), (5,6,1), (6,7,1), (7,8,1)]
  | 10 => [(0,1,2), (0,3,1), (0,5,1), (0,9,1), (1,2,2), (1,5,1), (1,7,1), (1,8,1), (2,3,1), (2,5,1), (2,7,1), (2,9,1), (3,5,1), (3,6,1), (3,7,1), (3,8,1), (3,9,1), (4,5,1), (5,6,1), (5,7,1), (5,9,1), (7,8,1)]
  | _ => []

def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | i :: rest => (rest.map fun j => (i,j)) ++ pairs rest

def total (i j : Nat) : Nat :=
  if (i,j) == (0,1) || (i,j) == (1,2) then 2 else 1

def red (n i j : Nat) : Nat :=
  ((witness n).find? (fun (a,b,_) => (a,b) == (i,j))).map (fun (_,_,c) => c) |>.getD 0

def blue (n i j : Nat) : Nat := total i j - red n i j

def degree (n : Nat) (color : Nat → Nat → Nat) (i : Nat) : Nat :=
  ((List.range n).map (fun j => if i<j then color i j else if j<i then color j i else 0)).sum

def valid (n : Nat) : Bool := (pairs (List.range n)).all fun (i,j) =>
  red n i j <= total i j &&
  (red n i j == 0 || degree n (red n) i != degree n (red n) j) &&
  (blue n i j == 0 || degree n (blue n) i != degree n (blue n) j)

theorem allUpperWitnesses :
  [valid 6, valid 7, valid 8, valid 9, valid 10] = [true,true,true,true,true] := by
  decide

#print axioms allUpperWitnesses

end TwoDoubledWitnesses
