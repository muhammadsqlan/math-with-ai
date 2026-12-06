import Std

/- Standalone finite checks for the examples in private film 1354.
   This file counts the film's construction. The separate, previously
   replayed graph-level classification is described in verification.md. -/
namespace Film1354

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def base (x y : Nat) : Bool :=
  let i := min x y
  let j := max x y
  i != j && j < 17 &&
    (if j < 8 then true
     else if j < 16 then i >= 8 || (i < 4 && j == i+8)
     else (i >= 4 && i < 8) || (i >= 12 && i < 16))

def drawing (x y : Nat) : Bool :=
  if x < 17 && y < 17 then base x y
  else 17 <= x && 17 <= y && x != y && (x-17)/9 == (y-17)/9

def reg (n : Nat) : Bool :=
  (List.range n).all fun x => ((List.range n).countP fun y => drawing x y) == 8

def triangles (n : Nat) : Nat :=
  ((List.range n).map fun x =>
    ((List.range n).map fun y =>
      if x < y && drawing x y then
        (List.range n).countP fun z => y < z && drawing x z && drawing y z
      else 0).sum).sum

def paths (n : Nat) : Nat :=
  ((List.range n).map fun x =>
    ((List.range n).map fun y =>
      if drawing x y then (List.range n).countP fun z => y < z && drawing x z && !drawing y z
      else 0).sum).sum

theorem examples :
    reg 17 = true ∧ triangles 17 = 124 ∧ paths 17 = 104 ∧
    reg 26 = true ∧ triangles 26 = 208 ∧ paths 26 = 104 ∧
    reg 35 = true ∧ triangles 35 = 292 ∧ paths 35 = 104 := by decide

theorem no_equality_order (b c : Nat) : 26 ≠ 9*b + 10*c := by omega

#print axioms examples
#print axioms no_equality_order
end Film1354
