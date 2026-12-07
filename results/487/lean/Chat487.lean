import Init

namespace Chat487

abbrev Mon := Nat × Nat × Nat

def deg (m : Mon) : Nat := m.1 + m.2.1 + m.2.2

def divides (u m : Mon) : Bool :=
  decide (u.1 ≤ m.1 ∧ u.2.1 ≤ m.2.1 ∧ u.2.2 ≤ m.2.2)

def H (a b c : Mon) (d : Nat) : Nat :=
  ((List.range (d + 1)).map fun y =>
    (List.range (d - y + 1)).countP fun z =>
      let u : Mon := (d - y - z, y, z)
      divides u a || divides u b || divides u c).sum

def Admissible (a b c : Mon) (e d : Nat) : Prop :=
  0 < e ∧ deg a = e ∧ deg b = e ∧ deg c = e ∧
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  0 < a.1 + b.1 + c.1 ∧
  0 < a.2.1 + b.2.1 + c.2.1 ∧
  0 < a.2.2 + b.2.2 + c.2.2 ∧ 0 < d ∧ d < e

def A : Mon := (25, 8, 8)
def B : Mon := (31, 5, 5)
def C : Mon := (12, 12, 17)

theorem valid : Admissible A B C 41 30 := by
  unfold Admissible
  decide

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem count29 : H A B C 29 = 172 := by decide
theorem count30 : H A B C 30 = 159 := by decide
theorem count31 : H A B C 31 = 147 := by decide

theorem gap : H A B C 30 ^ 2 < H A B C 29 * H A B C 31 := by
  rw [count29, count30, count31]
  decide

theorem refutation :
    ¬ (∀ (a b c : Mon) (e d : Nat), Admissible a b c e d →
        H a b c (d - 1) * H a b c (d + 1) ≤ H a b c d ^ 2) := by
  intro claim
  have h := claim A B C 41 30 valid
  rw [show (30 : Nat) - 1 = 29 by rfl, show (30 : Nat) + 1 = 31 by rfl,
      count29, count30, count31] at h
  exact (by decide : ¬ ((172 : Nat) * 147 ≤ 159 ^ 2)) h

#print axioms refutation
end Chat487
