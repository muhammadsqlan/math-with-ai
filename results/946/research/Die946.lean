import Init

namespace RollingStrip

inductive Row where
  | outer (south : Bool)
  | mid
  deriving DecidableEq

inductive Face where
  | up | down | north | south | west | east
  deriving DecidableEq

abbrev Frame := Face → Fin 6

-- These permutations give the old position of the face now in direction d.
def rollEast (o : Frame) : Face → Fin 6
  | .up => o .west
  | .east => o .up
  | .down => o .east
  | .west => o .down
  | .north => o .north
  | .south => o .south

def rollSouth (o : Frame) : Face → Fin 6
  | .up => o .north
  | .south => o .up
  | .down => o .south
  | .north => o .down
  | .east => o .east
  | .west => o .west

def rollNorth (o : Frame) : Face → Fin 6
  | .up => o .south
  | .north => o .up
  | .down => o .north
  | .south => o .down
  | .east => o .east
  | .west => o .west

-- From the outer row toward the middle: south from the top, north from the bottom.
def inward (s : Bool) (o : Frame) := if s then rollNorth o else rollSouth o
def inwardSide (s : Bool) : Face := if s then .north else .south

structure Edges where
  h : Row → Nat → Nat   -- h r k goes from column k-1 to k
  v : Bool → Nat → Nat  -- v s j joins outer row s to the middle at j

-- Connectivity is expressed by constancy on edges implying global constancy.
structure Circuit (n : Nat) (e : Edges) : Prop where
  hbit : ∀ r k, e.h r k ≤ 1
  vbit : ∀ s j, e.v s j ≤ 1
  left : ∀ r, e.h r 0 = 0
  right : ∀ r, e.h r n = 0
  outerDeg : ∀ s j, j < n → e.h (.outer s) j + e.h (.outer s) (j+1) + e.v s j = 2
  midDeg : ∀ j, j < n → e.h .mid j + e.h .mid (j+1) + e.v false j + e.v true j = 2
  connected : ∀ P : Row → Nat → Prop,
    (∀ r j, j+1 < n → e.h r (j+1) = 1 → (P r j ↔ P r (j+1))) →
    (∀ s j, j < n → e.v s j = 1 → (P (.outer s) j ↔ P .mid j)) →
    ∀ r j t k, j < n → k < n → (P r j ↔ P t k)

structure Rolling (n : Nat) (e : Edges) where
  frame : Row → Nat → Frame
  inj : ∀ r j, j < n → ∀ f g, frame r j f = frame r j g → f = g
  east : ∀ r j, j+1 < n → e.h r (j+1) = 1 → frame r (j+1) = rollEast (frame r j)
  vertical : ∀ s j, j < n → e.v s j = 1 → frame .mid j = inward s (frame (.outer s) j)

def cut (e : Edges) (k : Nat) := e.h (.outer false) k + e.h .mid k + e.h (.outer true) k

theorem cut_two {n : Nat} {e : Edges} (c : Circuit n e)
    (j : Nat) (hj : j+1 < n) : cut e (j+1) = 2 := by
  have evenCut (k : Nat) (hk : k ≤ n) : cut e k % 2 = 0 := by
    induction k with
    | zero => simp [cut, c.left]
    | succ k ih =>
      have old := ih (by omega)
      have t := c.outerDeg false k (by omega)
      have m := c.midDeg k (by omega)
      have b := c.outerDeg true k (by omega)
      unfold cut at old ⊢
      omega
  have pos : cut e (j+1) ≠ 0 := by
    intro z
    have hz (r : Row) : e.h r (j+1) = 0 := by
      unfold cut at z
      cases r with
      | mid => omega
      | outer s => cases s <;> omega
    have cross := c.connected (fun _ k => k ≤ j) (by
      intro r k _ edge
      by_cases h : k = j
      · subst k
        have := hz r
        omega
      · omega) (by intros; rfl) .mid j .mid (j+1) (by omega) hj
    omega
  have ev := evenCut (j+1) (by omega)
  have t := c.hbit (.outer false) (j+1)
  have m := c.hbit .mid (j+1)
  have b := c.hbit (.outer true) (j+1)
  unfold cut at *
  omega

theorem outer_rule {n : Nat} {e : Edges} (c : Circuit n e) (o : Rolling n e)
    (s : Bool) (j : Nat) (hj : j+1 < n) :
    e.h (.outer s) (j+1) = 1 ↔ o.frame (.outer s) j .up ≠ o.frame (.outer s) (j+1) .up := by
  constructor
  · intro edge equal
    rw [o.east _ j hj edge] at equal
    have bad := o.inj (.outer s) j (by omega) .up .west equal
    cases bad
  · intro different
    by_cases edge : e.h (.outer s) (j+1) = 1
    · exact edge
    have zero : e.h (.outer s) (j+1) = 0 := by have := c.hbit (.outer s) (j+1); omega
    have middle : e.h .mid (j+1) = 1 := by
      have two := cut_two c j hj
      have t := c.hbit (.outer false) (j+1)
      have m := c.hbit .mid (j+1)
      have b := c.hbit (.outer true) (j+1)
      unfold cut at two
      cases s <;> omega
    have vl : e.v s j = 1 := by
      have := c.outerDeg s j (by omega)
      have := c.hbit (.outer s) j
      have := c.vbit s j
      omega
    have vr : e.v s (j+1) = 1 := by
      have := c.outerDeg s (j+1) hj
      have := c.hbit (.outer s) (j+1+1)
      have := c.vbit s (j+1)
      omega
    have left := congrFun (o.vertical s j (by omega) vl) (inwardSide s)
    have across := congrFun (o.east .mid j hj middle) (inwardSide s)
    have right := congrFun (o.vertical s (j+1) hj vr) (inwardSide s)
    apply False.elim
    apply different
    cases s <;> simp [inwardSide, inward, rollSouth, rollNorth, rollEast] at left across right <;>
      exact left.symm.trans (across.symm.trans right)

theorem unique {n : Nat} {e f : Edges} (c : Circuit n e) (d : Circuit n f)
    (o : Rolling n e) (p : Rolling n f)
    (agree : ∀ s j, j < n → o.frame (.outer s) j .up = p.frame (.outer s) j .up) :
    (∀ r k, k ≤ n → e.h r k = f.h r k) ∧ (∀ s j, j < n → e.v s j = f.v s j) := by
  have hEq (r : Row) (k : Nat) (hk : k ≤ n) : e.h r k = f.h r k := by
    cases k with
    | zero => rw [c.left, d.left]
    | succ j =>
      by_cases internal : j+1 < n
      · have outer (s : Bool) : e.h (.outer s) (j+1) = f.h (.outer s) (j+1) := by
          have a := outer_rule c o s j internal
          have b := outer_rule d p s j internal
          rw [agree s j (by omega), agree s (j+1) internal] at a
          have ha := c.hbit (.outer s) (j+1)
          have hb := d.hbit (.outer s) (j+1)
          omega
        cases r with
        | outer s => exact outer s
        | mid =>
          have ce := cut_two c j internal
          have de := cut_two d j internal
          have t := outer false
          have b := outer true
          unfold cut at ce de
          omega
      · have eqn : j+1 = n := by omega
        change e.h r (j+1) = f.h r (j+1)
        rw [eqn, c.right, d.right]
  refine ⟨hEq, ?_⟩
  intro s j hj
  have ce := c.outerDeg s j hj
  have de := d.outerDeg s j hj
  have l := hEq (.outer s) j (by omega)
  have r := hEq (.outer s) (j+1) (by omega)
  omega

def SameEdges (n : Nat) (e f : Edges) : Prop :=
  (∀ r k, k ≤ n → e.h r k = f.h r k) ∧ (∀ s j, j < n → e.v s j = f.v s j)

def Matches {n : Nat} {e : Edges} (o : Rolling n e) (label : Row → Nat → Fin 6) : Prop :=
  ∀ r j, j < n → o.frame r j .up = label r j

def Ambiguous (n : Nat) (label : Row → Nat → Fin 6) : Prop :=
  ∃ e f : Edges, Circuit n e ∧ Circuit n f ∧
    (∃ o : Rolling n e, Matches o label) ∧ (∃ p : Rolling n f, Matches p label) ∧
    ¬ SameEdges n e f

theorem no_ambiguity (n : Nat) (label : Row → Nat → Fin 6) : ¬ Ambiguous n label := by
  rintro ⟨e, f, c, d, ⟨o, ho⟩, ⟨p, hp⟩, distinct⟩
  exact distinct (unique c d o p (fun s j hj => (ho (.outer s) j hj).trans (hp (.outer s) j hj).symm))

theorem registered :
    ¬ ∃ n : Nat, 10 ≤ n ∧ n % 2 = 0 ∧ ∃ label : Row → Nat → Fin 6, Ambiguous n label := by
  rintro ⟨n, _, _, label, ambiguous⟩
  exact no_ambiguity n label ambiguous

#print axioms registered
end RollingStrip
