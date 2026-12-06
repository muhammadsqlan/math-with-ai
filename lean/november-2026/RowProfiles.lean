import NineSearch
namespace Workings.RowProfiles
open Workings.Nine

/-- Standard coordinates for a color with six matching edges and one missed vertex. -/
def closed (m : Nat) := (List.range 6).all fun i =>
  m.testBit (2*i) == m.testBit (2*i+1)
def internal (d : Nat) := (List.range 6).countP fun i =>
  d.testBit (2*i) && d.testBit (2*i+1)
def bad (d : Nat) := (subsets 13 3).filter fun t =>
  t &&& d == 0 && (closed t || closed (d ||| t))

/-- Every triple contains the center and every other vertex occurs at most once. -/
def fan (center : Nat) (ts : List Nat) := ts.all (fun t => t.testBit center) &&
  (List.range 13).all (fun x => x == center || ts.countP (fun t => t.testBit x) ≤ 1)

def profile (d : Nat) : Bool :=
  let k := internal d
  let ts := bad d
  if k>1 then true
  else if !d.testBit 12 then ts.length ≤ 2+2*k && fan 12 ts
  else if k==0 then ts.length ≤ 1
  else ts.length ≤ 4 && (List.range 13).any (fun x => !d.testBit x && fan x ts)

theorem allRows (d : Nat) (h : d ∈ subsets 13 4) : profile d = true := by
  have table : (subsets 13 4).all profile = true := by native_decide
  exact List.all_eq_true.mp table d h

#print axioms allRows
end Workings.RowProfiles
