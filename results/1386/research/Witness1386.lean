import Std

/- Column j is in 0,...,8. Row r is in 0,...,4.
   The film numbers columns 1,...,9. Labels are entries in the five-digit words. -/
namespace Film1386

abbrev Column := Fin 9
abbrev Row := Fin 5
abbrev Vertex := Column × Row

def labels : Vector (Vector Nat 5) 9 :=
  #v[#v[0,1,0,0,1], #v[0,0,1,1,0], #v[2,0,0,0,0],
     #v[0,0,1,1,0], #v[0,1,0,0,1], #v[0,0,1,1,0],
     #v[2,0,0,0,0], #v[0,0,1,1,0], #v[0,1,0,0,1]]

def label (v : Vertex) : Nat := (labels.get v.1).get v.2

/-- Undirected Cartesian product. Successor is tested in both directions.
    Natural addition in a column index leaves the ends open.
    Modular addition in a row index closes each pentagon. -/
def adjacent (u v : Vertex) : Bool :=
  (u.1 == v.1 && ((u.2.val + 1) % 5 == v.2.val || (v.2.val + 1) % 5 == u.2.val)) ||
  (u.2 == v.2 && (u.1.val + 1 == v.1.val || v.1.val + 1 == u.1.val))

def vertices : List Vertex :=
  (List.finRange 9).flatMap fun j => (List.finRange 5).map fun r => (j,r)

def neighborSum (v : Vertex) : Nat :=
  ((vertices.filter (adjacent v)).map label).sum

def weight : Nat := (vertices.map label).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem entries_allowed : ∀ j : Column, ∀ r : Row, label (j,r) ≤ 2 := by decide
theorem zeros_protected : ∀ j : Column, ∀ r : Row,
    label (j,r) = 0 → 2 ≤ neighborSum (j,r) := by decide
theorem weight_eighteen : weight = 18 := by decide
theorem parameters_and_comparison :
    4 ≤ (9 : Nat) ∧ 3 ≤ (5 : Nat) ∧ 3 * weight = 54 ∧
    3 * weight < (9 + 2) * 5 := by decide

#print axioms entries_allowed
#print axioms zeros_protected
#print axioms weight_eighteen
#print axioms parameters_and_comparison

end Film1386
