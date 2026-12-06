import Std
set_option maxHeartbeats 0
namespace Workings.SixWindows

abbrev Edge := Nat × Nat
def key (e : Edge) := let v := max e.1 e.2; v*(v-1)/2 + min e.1 e.2
def vertices (e : Edge) := (1 <<< e.1) ||| (1 <<< e.2)
def initial : List Edge := (List.range 6).map fun i => (2*i,2*i+1)
def usedInitial := initial.foldl (fun m e => m ||| (1 <<< key e)) 0

/-- At a window boundary the two vertices of the departing edge and the bye are
    free. A new edge must join the bye to one of the departing endpoints. -/
def children (p k used bye : Nat) (old : Edge) : List (Edge × Nat) :=
  [(old.1,old.2), (old.2,old.1)].filterMap fun (v,newBye) =>
    let e := (v,bye)
    if used.testBit (key e) || (initial.take (k+6-p)).any (fun f => vertices f &&& vertices e != 0)
    then none else some (e,newBye)

def possible (p : Nat) : Nat → Nat → Nat → Nat → List Edge → Bool
  | 0, _, _, _, _ => true
  | _+1, _, _, _, [] => false
  | fuel+1, k, used, bye, old::tail =>
    (children p k used bye old).any fun (e,b) =>
      possible p fuel (k+1) (used ||| (1 <<< key e)) b (tail++[e])

/-- A completed sequence of admissible choices. No choices of orientation
    are fixed after the initial six disjoint edges have received labels. -/
inductive Completion (p : Nat) : Nat → Nat → Nat → Nat → List Edge → Prop
  | done {k used bye q} : Completion p 0 k used bye q
  | step {fuel k used bye old tail e b} :
      (e,b) ∈ children p k used bye old →
      Completion p fuel (k+1) (used ||| (1 <<< key e)) b (tail++[e]) →
      Completion p (fuel+1) k used bye (old::tail)

theorem complete_sound {p n k used bye q} (h : Completion p n k used bye q) :
    possible p n k used bye q = true := by
  induction h with
  | done => rfl
  | @step fuel k u b old tail edge next mem _ ih =>
    exact List.any_eq_true.mpr ⟨(edge,next),mem,ih⟩

def check (p : Nat) := possible p (p-6) 6 usedInitial 12 initial

theorem sixExclusion : ∀ p ∈ [65,71,77], ¬Completion p (p-6) 6 usedInitial 12 initial := by
  have h : [65,71,77].all (fun p => !check p) = true := by native_decide
  intro p hp yes
  have no := List.all_eq_true.mp h p hp
  have ok : check p = true := complete_sound yes
  simp [ok] at no
#print axioms sixExclusion
end Workings.SixWindows
