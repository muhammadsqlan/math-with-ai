import Init

namespace Sun453

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def A (m n : Nat) : Nat :=
  ((List.range (n + 1)).map (fun k => (choose (n + k) k) ^ m)).sum

def Registered : Prop :=
  ∀ m n : Nat, 5 ≤ m → 1 ≤ n →
    A m n ^ 2 ≤ A m (n - 1) * A m (n + 1)

def Strengthened : Prop :=
  ∀ m n : Nat, 2 ≤ m → 1 ≤ n →
    A m n ^ 2 < A m (n - 1) * A m (n + 1)

theorem registered_of_strengthened (h : Strengthened) : Registered := by
  intro m n hm hn
  exact Nat.le_of_lt (h m n (Nat.le_trans (by decide : 2 ≤ 5) hm) hn)

end Sun453
