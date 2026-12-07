import Init

namespace AuxiliaryNim

abbrev Rules := Nat → Nat → Bool

def tab {α : Type} (step : Nat → Array α → α) : Nat → Array α
  | 0 => #[]
  | n + 1 =>
    let previous := tab step n
    previous.push (step n previous)

def children (E : Rules) (x : Nat) : List Nat :=
  (List.range x).filter (E x)

def depth (E : Rules) (v : Nat) : Nat :=
  let ds := tab (fun x (prev : Array Nat) =>
    (children E x).foldl (fun h y => max h (prev[y]! + 1)) 0) (v + 1)
  ds[v]!

def mex (xs : List Nat) : Nat :=
  ((List.range (xs.length + 1)).find? (fun t => !xs.contains t)).getD (xs.length + 1)

def value (E : Rules) (v k : Nat) : Nat :=
  let rows := tab (fun x (prev : Array (Array Nat)) =>
    tab (fun i (own : Array Nat) =>
      let other := (children E x).flatMap (fun y => prev[y]!.toList.take (i + 1))
      mex (own.toList ++ other)) (k + 1)) (v + 1)
  rows[v]![k]!

def universalAt (d k₀ : Nat) : Prop :=
  ∀ (E : Rules) (v k : Nat), depth E v = d → k₀ ≤ k → value E v k = k + d

def sharpThreshold : Prop :=
  ∀ d k₀ : Nat, universalAt d k₀ ↔ d * d / 4 ≤ k₀

def gainBound (d r : Nat) : Nat :=
  (List.range (r + 1)).foldl (fun best t => max best (t * (d - t))) 0

def sharpGainThreshold : Prop :=
  ∀ d r k₀ : Nat, 1 ≤ r → r ≤ d →
    ((∀ (E : Rules) (v k : Nat), depth E v = d → k₀ ≤ k → k + r ≤ value E v k) ↔
      gainBound d r ≤ k₀)

def witness (q : Nat) : Rules := fun x y =>
  if x ≤ q then decide (y < x) else decide (x = y + 1)

example : depth (witness 2) 4 = 4 := by decide
example : value (witness 2) 4 3 = 4 := by decide
example : value (witness 2) 4 4 = 8 := by decide

end AuxiliaryNim
