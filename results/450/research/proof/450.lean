/- A size-preserving bijection for the mixed tree patterns 31245,0-1- and 31245,1-0-.
   Lean 4.36.0, using only its implicit Init import. -/
namespace Mixed31245

/-- A nonempty ordered binary tree. Option Tree includes the empty tree. -/
inductive Tree where
  | leaf
  | leftOnly (t : Tree)
  | rightOnly (t : Tree)
  | fork (l r : Tree)

namespace Tree

def left : Tree → Option Tree
  | .leftOnly t | .fork t _ => some t
  | _ => none

def right : Tree → Option Tree
  | .rightOnly t | .fork _ t => some t
  | _ => none

def nodes : Tree → Nat
  | .leaf => 1
  | .leftOnly t | .rightOnly t => nodes t + 1
  | .fork l r => nodes l + nodes r + 1

def turn : Tree → Tree
  | .leaf => .leaf
  | .leftOnly t => .leftOnly (turn t)
  | .rightOnly t => .rightOnly (turn t)
  | .fork l r => .fork (turn r) (turn l)

@[simp] theorem turn_twice (t : Tree) : turn (turn t) = t := by
  induction t <;> simp [turn, *]

@[simp] theorem nodes_turn (t : Tree) : nodes (turn t) = nodes t := by
  induction t <;> simp [turn, nodes, *, Nat.add_comm]

/-- Search all vertices of a nonempty subtree, including its root. -/
def somewhere (p : Tree → Bool) : Tree → Bool
  | .leaf => p .leaf
  | .leftOnly t => p (.leftOnly t) || somewhere p t
  | .rightOnly t => p (.rightOnly t) || somewhere p t
  | .fork l r => p (.fork l r) || (somewhere p l || somewhere p r)

@[simp] theorem somewhere_true (t : Tree) :
    somewhere (fun _ => true) t = true := by
  cases t <;> rfl

theorem somewhere_turn {p q : Tree → Bool}
    (transport : ∀ u, q (turn u) = p u) (t : Tree) :
    somewhere q (turn t) = somewhere p t := by
  induction t with
  | leaf => exact transport .leaf
  | leftOnly u ih =>
    change (q (turn (.leftOnly u)) || somewhere q (turn u)) = _
    rw [transport, ih]
    rfl
  | rightOnly u ih =>
    change (q (turn (.rightOnly u)) || somewhere q (turn u)) = _
    rw [transport, ih]
    rfl
  | fork l r ihl ihr =>
    change (q (turn (.fork l r)) || (somewhere q (turn r) || somewhere q (turn l))) = _
    rw [transport, ihr, ihl, Bool.or_comm (somewhere p r) (somewhere p l)]
    rfl

end Tree

inductive Mode where
  | child
  | descendant

/-- The supplied subtree is the host's child on the prescribed side. -/
def Mode.accept : Mode → (Tree → Bool) → Option Tree → Bool
  | _, _, none => false
  | .child, p, some t => p t
  | .descendant, p, some t => Tree.somewhere p t

/-- Constructors of mixed patterns needed for the two five-vertex trees. -/
inductive Pattern where
  | tip
  | right (mode : Mode) (p : Pattern)
  | fork (lm : Mode) (l : Pattern) (rm : Mode) (r : Pattern)

def rooted : Pattern → (Tree → Bool)
  | .tip => fun _ => true
  | .right m p => fun t => m.accept (rooted p) t.right
  | .fork lm l rm r => fun t => lm.accept (rooted l) t.left && rm.accept (rooted r) t.right

/-- Each of the two arms consists of a vertex and its right leaf. -/
def pat (lm rm a b : Mode) : Pattern :=
  .fork lm (.right a .tip) rm (.right b .tip)

def hasRight (t : Tree) : Bool := t.right.isSome

theorem rooted_arm (m : Mode) : rooted (.right m .tip) = hasRight := by
  funext t
  cases m <;> cases t <;> simp [rooted, Mode.accept, Tree.right, hasRight]

theorem rooted_pattern (lm rm a b : Mode) (t : Tree) :
    rooted (pat lm rm a b) t = (lm.accept hasRight t.left && rm.accept hasRight t.right) := by
  change (lm.accept (rooted (.right a .tip)) t.left &&
          rm.accept (rooted (.right b .tip)) t.right) = _
  rw [rooted_arm, rooted_arm]

@[simp] theorem hasRight_turn (t : Tree) : hasRight t.turn = hasRight t := by
  cases t <;> rfl

@[simp] theorem someRight_turn (t : Tree) :
    Tree.somewhere hasRight t.turn = Tree.somewhere hasRight t :=
  Tree.somewhere_turn hasRight_turn t

theorem rooted_swap (a b c d : Mode) (t : Tree) :
    rooted (pat .child .descendant c d) t.turn = rooted (pat .descendant .child a b) t := by
  cases t <;> simp [rooted_pattern, Tree.turn, Tree.left, Tree.right, Mode.accept, Bool.and_comm]

def occurs (p : Pattern) : Option Tree → Bool
  | none => false
  | some t => Tree.somewhere (rooted p) t

def turnAll : Option Tree → Option Tree := Option.map Tree.turn

def order : Option Tree → Nat
  | none => 0
  | some t => t.nodes

@[simp] theorem turnAll_twice (t : Option Tree) : turnAll (turnAll t) = t := by
  cases t <;> simp [turnAll]

@[simp] theorem order_turn (t : Option Tree) : order (turnAll t) = order t := by
  cases t <;> simp [turnAll, order]

theorem occurs_turn (a b c d : Mode) (t : Option Tree) :
    occurs (pat .child .descendant c d) (turnAll t) =
    occurs (pat .descendant .child a b) t := by
  cases t with
  | none => rfl
  | some u => exact Tree.somewhere_turn (rooted_swap a b c d) u

abbrev Avoiders (n : Nat) (p : Pattern) :=
  { t : Option Tree // order t = n ∧ occurs p t = false }

def restrict {p q : Pattern} (h : ∀ t, occurs q (turnAll t) = occurs p t)
    (n : Nat) (x : Avoiders n p) : Avoiders n q := by
  refine ⟨turnAll x.val, ?_, ?_⟩
  · rw [order_turn]
    exact x.property.1
  · rw [h]
    exact x.property.2

structure Bijection (A B : Type) where
  forward : A → B
  backward : B → A
  left_inverse : ∀ x, backward (forward x) = x
  right_inverse : ∀ y, forward (backward y) = y

/-- The four modes are the two independently selectable leaf edges in each pattern. -/
def avoiderBijection (n : Nat) (a b c d : Mode) :
    Bijection (Avoiders n (pat .descendant .child a b))
              (Avoiders n (pat .child .descendant c d)) := by
  have h := occurs_turn a b c d
  have g (t : Option Tree) :
      occurs (pat .descendant .child a b) (turnAll t) =
      occurs (pat .child .descendant c d) t := by
    simpa only [turnAll_twice] using (h (turnAll t)).symm
  exact ⟨restrict h n, restrict g n,
    fun x => Subtype.ext (turnAll_twice x.val),
    fun y => Subtype.ext (turnAll_twice y.val)⟩

#print axioms avoiderBijection
end Mixed31245
