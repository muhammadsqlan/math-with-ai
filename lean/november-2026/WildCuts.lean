import Std
namespace Workings.WildCuts

/-- Standard labeling after ordering the three triples and the four-set. -/
def block (v : Fin 13) : Fin 4 :=
  if v.val<4 then 0 else if v.val<7 then 1 else if v.val<10 then 2 else 3
def root (i : Fin 4) : Fin 13 := #[0,4,7,10][i.val]!
def wild : List (Fin 13 × Fin 13) :=
  (List.finRange 13).filterMap fun v =>
    if v = root (block v) then none else some (root (block v),v)
theorem nine_edges : wild.length = 9 ∧ wild.Nodup := by decide +kernel

abbrev Edges := Fin 13 → Fin 13 → Prop
def Closed (E : Edges) (c : Fin 13 → Bool) : Prop :=
  ∀ i j, E i j → c i = c j
def Connected (E : Edges) : Prop :=
  ∀ c, Closed E c → ∀ i j, c i = c j
def withWild (E : Edges) : Edges := fun i j =>
  E i j ∨ (i,j) ∈ wild ∨ (j,i) ∈ wild

def sealed (E : Edges) (m : Nat) := Closed E (fun v => m.testBit (block v).val)
def tests : List Nat := [1,2,4,8,3,5,9]
def code (f : Fin 4 → Bool) := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
  (if f 2 then 4 else 0) + (if f 3 then 8 else 0)

private theorem mask_cases (f : Fin 4 → Bool) :
    (∀ i j, f i = f j) ∨ ∃ m ∈ tests,
      (∀ i, f i = m.testBit i.val) ∨ (∀ i, f i = !(m.testBit i.val)) := by
  have test : ∀ a b c d : Bool, let g : Fin 4 → Bool := fun i => #[a,b,c,d][i.val]!
    (∀ i j, g i = g j) ∨ ∃ m ∈ tests,
      (∀ i, g i = m.testBit i.val) ∨ (∀ i, g i = !(m.testBit i.val)) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  have same : (fun i : Fin 4 => #[f 0,f 1,f 2,f 3][i.val]!) = f := by
    funext ⟨i,hi⟩
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> rfl
  have sameAt (i : Fin 4) : #[f 0,f 1,f 2,f 3][i.val]! = f i := congrFun same i
  simpa only [sameAt] using test (f 0) (f 1) (f 2) (f 3)

/-- Checking the seven cuts suffices for genuine connectivity after adding the nine star edges. -/
theorem connect_of_unsealed (E : Edges) (openCuts : ∀ m ∈ tests, ¬sealed E m) :
    Connected (withWild E) := by
  intro c constant i j
  have collapse (v : Fin 13) : c v = c (root (block v)) := by
    by_cases eq : v = root (block v)
    · exact congrArg c eq
    · apply Eq.symm
      apply constant
      right; left
      apply List.mem_filterMap.mpr
      exact ⟨v,(by exact (show ∀ t : Fin 13, t ∈ List.finRange 13 by decide) v),by simp [eq]⟩
  rcases mask_cases (fun b => c (root b)) with same | ⟨m,hm,h|h⟩
  · exact (collapse i).trans ((same _ _).trans (collapse j).symm)
  · apply False.elim (openCuts m hm ?_)
    intro x y edge
    have eq := constant x y (Or.inl edge)
    rw [collapse x,collapse y,h,h] at eq
    exact eq
  · apply False.elim (openCuts m hm ?_)
    intro x y edge
    have eq := constant x y (Or.inl edge)
    rw [collapse x,collapse y,h,h] at eq
    simpa using eq

#print axioms nine_edges
#print axioms connect_of_unsealed
end Workings.WildCuts
