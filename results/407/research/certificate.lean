import Init
namespace Chat407

abbrev Edge := Nat → Nat → Bool

def count (n : Nat) (g : Edge) : Nat :=
  (List.range (2^n)).countP fun s =>
    let vs := (List.range n).filter (fun i => s.testBit i)
    !vs.isEmpty && (List.range (2^n)).all (fun a =>
      let l := vs.filter (fun i => a.testBit i)
      let r := vs.filter (fun i => !(a.testBit i))
      l.isEmpty || r.isEmpty || l.any (fun i => r.any (g i)))

def cycle6 (i j : Nat) : Bool :=
  (i+1)%6 == j || (j+1)%6 == i

def twoTriangles (i j : Nat) : Bool :=
  i != j && i/3 == j/3

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem terminals :
    count 4 (fun _ _ => false) = 4 ∧
    count 6 cycle6 = 31 ∧ count 6 twoTriangles = 14 := by decide

theorem coreBound (r a b u e t z : Nat)
    (h1 : 3*a + 4*b + u = 4*r + 2) (h2 : e = 6*r + 3)
    (h3 : t + 2*(a + 2*b) = 3*(4*r + 2))
    (h4 : 4*r + 2 ≤ z + b) : 17*r + 11 ≤ e + t + z := by
  have ht : a + 2*b ≤ 2*r := by omega
  omega

theorem strictGap (k r : Nat) (hr : 2 ≤ r) :
    11*(k+r) + 21 < 11*k + (17*r + 11) := by omega

def extremal (i j : Nat) : Bool :=
  if i < 6 ∧ j < 6 then cycle6 i j
  else if i < 6 ∨ j < 6 then true
  else (i-6)/4 != (j-6)/4

def regular (n d : Nat) (g : Edge) : Prop :=
  (∀ i : Fin n, g i i = false) ∧
  (∀ i j : Fin n, g i j = g j i) ∧
  (∀ i : Fin n, (List.range n).countP (g i) = d)

def isomorphic (n : Nat) (g h : Edge) : Prop :=
  ∃ p : Fin n → Fin n,
    (∀ i j, p i = p j → i = j) ∧ (∀ j, ∃ i, p i = j) ∧
    ∀ i j : Fin n, g i j = h (p i) (p j)

def fullStatement : Prop :=
  ∀ q : Nat, 2 ≤ q →
    let n := 4*q + 2
    regular n (n-4) extremal ∧ count n extremal + (11*q+22) = 2^n ∧
    ∀ g : Edge, regular n (n-4) g →
      count n g + (11*q+22) ≤ 2^n ∧
      (count n g = count n extremal ↔ isomorphic n g extremal)

#check fullStatement
#print axioms terminals
#print axioms coreBound
#print axioms strictGap
end Chat407
