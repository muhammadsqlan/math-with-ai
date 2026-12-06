import Std
namespace Workings.LadderWitness

abbrev Bounds := List (Nat × Nat)
def bit (i : Nat) := 2^i
def rail : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, p => rail i p ||| bit (2*i+p)
def mask (s : Nat) := rail (s%8) 0 ||| rail (s/8%8) 1 ||| ((s/64)*bit 14)

/-- Immediate rail/rung constraints and the upper/lower masks of extra points. -/
def predecessors (extra : Bounds) (v : Nat) : Nat :=
  let base :=
    if v<14 then
      (if 2≤v then bit (v-2) else 0) |||
      (if 3≤v ∧ v-3≠1 ∧ v-3≠9 then bit (v-3) else 0)
    else ((extra[v-14]?.getD (0,0)).1)
  let add := fun k => if ((extra[k]?.getD (0,0)).2).testBit v then bit (14+k) else 0
  base ||| add 0 ||| add 1

/-- Ordered pairs of (last vertex, step length) for the two rails and new vertices. -/
def endings (s : Nat) : List (Nat × Nat) :=
  let i := s%8
  let j := s/8%8
  (if i>0 then [(2*(i-1),1)] else []) ++ (if j>0 then [(2*(j-1)+1,8)] else []) ++
  (if s.testBit 6 then [(14,64)] else []) ++ (if s.testBit 7 then [(15,128)] else [])

def steps (s : Nat) (p : Nat → Nat) :=
  (endings s).filter fun (v,d) => mask (s-d) &&& p v == p v

def table (p : Nat → Nat) : Nat → List Nat
  | 0 => [1]
  | t+1 =>
    let past := table p t
    let count := ((steps (t+1) p).map (fun (_,d) => past[d-1]?.getD 0)).sum
    count :: past

def orders (extra : Bounds) (before : Option (Nat × Nat)) :=
  let p := fun v => predecessors extra v ||| (match before with
    | none => 0
    | some (x,y) => if v=y then bit x else 0)
  (table p (64 * bit extra.length - 1)).headD 0

def census (extra : Bounds) :=
  let n := 14+extra.length
  let all := orders extra none
  let nums := (List.range n).flatMap fun v => (List.range v).map fun u =>
    let a := orders extra (some (u,v)); min a (all-a)
  (nums.foldl max 0,all)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem baseOrders : orders [] none = 725 := by decide +kernel
#print axioms baseOrders
end Workings.LadderWitness
