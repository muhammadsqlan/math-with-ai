import CertifiedCore
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators

namespace Broadcast1485

inductive Port where | N | E | S | W
  deriving DecidableEq, Repr
open Port

instance : Fintype Port where
  elems := {N,E,S,W}
  complete := by intro p; cases p <;> decide

abbrev Location := Int × Int
abbrev Vertex := Location × Port
abbrev Placement := Location → Port → Bool

def cw : Port → Port
  | N=>E | E=>S | S=>W | W=>N
def ccw : Port → Port
  | N=>W | E=>N | S=>E | W=>S
def opposite : Port → Port
  | N=>S | E=>W | S=>N | W=>E

def step : Location → Port → Location
  | (x,y),N=>(x,y+1)
  | (x,y),E=>(x+1,y)
  | (x,y),S=>(x,y-1)
  | (x,y),W=>(x-1,y)

theorem step_inv (l : Location) (p : Port) : step (step l p) (opposite p) = l := by
  rcases l with ⟨x,y⟩; cases p <;> simp [step,opposite]

def next (v : Vertex) : Finset Vertex :=
  {(v.1,cw v.2),(v.1,ccw v.2),(step v.1 v.2,opposite v.2)}

def adjacent (u v : Vertex) : Prop := v ∈ next u

theorem next_noloop (u : Vertex) : ¬ adjacent u u := by
  rcases u with ⟨⟨x,y⟩,p⟩
  cases p <;> simp [adjacent,next,step,cw,ccw,opposite]

theorem next_symm {u v : Vertex} (h : adjacent u v) : adjacent v u := by
  rcases u with ⟨l,p⟩
  simp only [adjacent,next,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h <;> subst v <;>
    cases p <;> simp [adjacent,next,step,cw,ccw,opposite]

def ball1 (v : Vertex) : Finset Vertex := insert v (next v)
def ball2 (v : Vertex) : Finset Vertex := (ball1 v).biUnion ball1

def towerCount (T : Placement) (B : Finset Vertex) : Nat :=
  ∑ v ∈ B, on (T v.1 v.2)

/-- Graph-based reception; the nested balls give distance 0/1/2 weights. -/
def reception3 (T : Placement) (v : Vertex) : Nat :=
  on (T v.1 v.2) + towerCount T (ball1 v) + towerCount T (ball2 v)

def reception2 (T : Placement) (v : Vertex) : Nat :=
  on (T v.1 v.2) + towerCount T (ball1 v)

def covered3 (T : Placement) : Prop := ∀ v, 2 ≤ reception3 T v
def covered2 (T : Placement) : Prop := ∀ v, 2 ≤ reception2 T v

def normalReception3 (T : Placement) (l : Location) (p : Port) : Nat :=
  3 * on (T l p) + 2 * on (T l (cw p)) + 2 * on (T l (ccw p)) + on (T l (opposite p)) +
  2 * on (T (step l p) (opposite p)) +
  on (T (step l p) (cw p)) + on (T (step l p) (ccw p)) +
  on (T (step l (cw p)) (opposite (cw p))) +
  on (T (step l (ccw p)) (opposite (ccw p)))

def normalReception2 (T : Placement) (l : Location) (p : Port) : Nat :=
  2 * on (T l p) + on (T l (cw p)) + on (T l (ccw p)) + on (T (step l p) (opposite p))

@[simp] theorem singleton_union_eq_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    {a} ∪ s = insert a s := by ext x; simp

def localBall2 (l : Location) (p : Port) : Finset Vertex :=
  {(l,p),(l,cw p),(l,ccw p),(l,opposite p),
   (step l p,opposite p),(step l p,cw p),(step l p,ccw p),
   (step l (cw p),opposite (cw p)),(step l (ccw p),opposite (ccw p))}

set_option maxHeartbeats 2400000 in
theorem ball2_expanded (l : Location) (p : Port) :
    ball2 (l,p) = localBall2 l p := by
  rcases l with ⟨x,y⟩
  cases p <;> ext w <;>
    simp [ball2,ball1,next,localBall2,step,cw,ccw,opposite,Finset.biUnion_insert] <;> tauto

theorem rec3_expanded (T : Placement) (l : Location) (p : Port) :
    reception3 T (l,p) = normalReception3 T l p := by
  rcases l with ⟨x,y⟩
  have x1 : x+1 ≠ x := by omega
  have x2 : x-1 ≠ x := by omega
  have x3 : x+1 ≠ x-1 := by omega
  have y1 : y+1 ≠ y := by omega
  have y2 : y-1 ≠ y := by omega
  have y3 : y+1 ≠ y-1 := by omega
  cases p <;> simp [reception3,normalReception3,towerCount,ball2_expanded,localBall2,ball1,next,step,cw,ccw,opposite,
    Finset.sum_insert,Prod.mk.injEq,x1,x2,x3,Ne.symm x1,Ne.symm x2,Ne.symm x3,y1,y2,y3,Ne.symm y1,Ne.symm y2,Ne.symm y3] <;> omega

theorem rec2_expanded (T : Placement) (l : Location) (p : Port) :
    reception2 T (l,p) = normalReception2 T l p := by
  rcases l with ⟨x,y⟩
  cases p <;> simp [reception2,normalReception2,towerCount,ball1,next,step,cw,ccw,opposite,
    Finset.sum_insert] <;> omega

#print axioms next_symm
#print axioms rec3_expanded
#print axioms rec2_expanded
end Broadcast1485
