import Std
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace CubeCorners

/-- Vertex 4*x+2*y+z, using low bits to encode corner coordinates. -/
abbrev Vertex := Fin 8
abbrev Edge := Vertex × Vertex
abbrev Axis := Fin 3
abbrev AxisOrder := Axis × Axis × Axis

def corners : List Vertex := List.finRange 8

def axes : List AxisOrder :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def bit (v : Vertex) (i : Axis) : Bool := v.val.testBit (2-i.val)

def makeVertex (x y z : Bool) : Vertex :=
  ⟨((if x then 4 else 0) + (if y then 2 else 0) + (if z then 1 else 0)) % 8, Nat.mod_lt _ (by decide)⟩

def moveV : AxisOrder → Vertex → Vertex → Vertex
  | (a,b,c), f, v =>
    makeVertex (xor (bit v a) (bit f 0)) (xor (bit v b) (bit f 1)) (xor (bit v c) (bit f 2))

def unordered (u v : Vertex) : Edge := if u ≤ v then (u,v) else (v,u)

def moveE (s : AxisOrder) (f : Vertex) (e : Edge) : Edge :=
  unordered (moveV s f e.1) (moveV s f e.2)

def isEdge (e : Edge) : Bool :=
  decide (e.1 < e.2) && [1,2,4].contains (e.1.val ^^^ e.2.val)

def edges : List Edge := (corners.flatMap fun a => corners.map fun b => (a,b)).filter isEdge

def disjoint (e f : Edge) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

def diagonal : Edge × Edge := ((0,4),(3,7))
def adjacent : Edge × Edge := ((0,4),(2,6))
def perpendicular : Edge × Edge := ((1,5),(0,2))

def canonical (e f : Edge) : Bool :=
  [(e,f),(f,e)].any
    (fun p => [diagonal,adjacent,perpendicular].contains p)

def hasCanonicalImage (e f : Edge) : Bool :=
  axes.any fun s => corners.any fun g => canonical (moveE s g e) (moveE s g f)

theorem twelveEdges : edges.length = 12 := by decide
theorem eightyFourOrderedDisjointPairs :
    ((edges.flatMap fun e => edges.filter (disjoint e)).length) = 84 := by decide

theorem allDisjointPairsNormalize :
    edges.all (fun e => edges.all (fun f => !disjoint e f || hasCanonicalImage e f)) = true := by
  decide

#print axioms twelveEdges
#print axioms eightyFourOrderedDisjointPairs
#print axioms allDisjointPairsNormalize

end CubeCorners
