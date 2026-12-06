import Init

namespace Ballot31

abbrev State := List Nat
abbrev Move := Nat × Nat × Nat
def initial : State := List.replicate 31 1

def fire (s : State) (m : Move) : Option State := do
  let (a, b, c) := m
  guard (0 < a ∧ a < b ∧ b < c ∧ c ≤ 31)
  let v ← s[a - 1]?
  let w ← s[b - 1]?
  let x ← s[c - 1]?
  guard (0 < v ∧ v = w ∧ v = x)
  return ((s.set (a - 1) (2 * v)).set (b - 1) (max 1 (v / 2))).set (c - 1) (2 * v + 1)

def Reaches (s t : State) : Prop :=
  ∃ ms : List Move, ms.foldlM fire s = some t

def stable (s : State) : Bool := s.all fun v => decide (s.count v ≤ 2)

def ancestors : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v => if v = 0 then [] else v :: ancestors fuel (v / 2)

def ranked (s : State) (root : Nat) : List Nat :=
  (List.range' 1 31).filter fun a =>
    let v := (s[a - 1]?).getD 0
    (ancestors v v).contains root

def Ballot (s : State) : Prop :=
  ∀ v i a b : Nat, 0 < v → (ranked s (2 * v))[i]? = some a →
    (ranked s (2 * v + 1))[i]? = some b → a < b

def moves : List Move :=
  [(1,2,3), (2,4,5), (12,13,14), (4,6,7), (1,2,12), (3,5,7),
   (2,5,6), (13,15,16), (2,4,13), (15,17,18), (4,5,8), (6,14,16),
   (5,9,10), (4,5,15), (12,13,15), (5,9,11), (14,17,19), (8,18,19),
   (3,6,8), (6,10,11), (17,18,20), (1,2,4), (2,5,13), (7,16,19),
   (5,9,10), (18,21,22), (21,23,24), (23,25,26), (10,16,20), (14,17,18),
   (5,21,23), (2,5,14), (22,24,26), (6,10,22), (16,17,21), (11,20,26),
   (13,18,23), (10,20,21), (17,20,24), (16,17,18), (17,20,25), (20,27,28),
   (5,17,20), (24,25,28), (17,25,27), (25,29,30), (9,29,31), (27,30,31),
   (9,17,25), (10,24,27), (21,28,31), (8,22,27), (3,6,10), (5,9,16),
   (19,26,31), (1,2,5), (4,14,16), (17,29,30), (18,20,25), (12,13,18),
   (15,23,25), (9,17,20), (13,20,23), (2,9,14), (24,28,30), (17,28,29),
   (9,17,20), (6,22,24), (7,11,21), (11,26,30), (22,26,29), (17,26,28)]

def finish : State :=
  [16,8,24,18,17,12,28,26,4,25,14,20,10,9,22,19,2,21,30,5,29,6,11,13,23,1,27,3,7,15,31]

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

example : (List.range' 1 31).all (fun v => decide (finish.count v = 1)) = true := by decide

theorem checked : Reaches initial finish ∧ stable finish = true ∧
    (ranked finish 2)[5]? = some 12 ∧ (ranked finish 3)[5]? = some 11 := by
  refine ⟨⟨moves, ?_⟩, ?_, ?_, ?_⟩ <;> decide

theorem ballot31_false :
    ¬ (∀ s : State, Reaches initial s → stable s = true → Ballot s) := by
  intro h
  obtain ⟨reach, st, left, right⟩ := checked
  exact (by decide : ¬ (12 < 11)) (h finish reach st 1 5 12 11 (by decide) left right)

#print axioms ballot31_false
end Ballot31
