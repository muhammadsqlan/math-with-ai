import Std
namespace Workings.WildLift

def Connected {V : Type} (E : V → V → Prop) :=
  ∀ c : V → Bool, (∀ x y, E x y → c x = c y) → ∀ x y, c x = c y

/-- Adjoin one vertex and attach it by a color edge. Edges of W keep both old endpoints. -/
theorem lift_color {V : Type} {color wild : V → V → Prop}
    {large : Option V → Option V → Prop}
    (small : Connected (fun x y => color x y ∨ wild x y))
    (keep : ∀ x y, color x y → large (some x) (some y))
    (attach : ∃ x, large none (some x)) :
    Connected (fun x y => large x y ∨ ∃ a b, x = some a ∧ y = some b ∧ wild a b) := by
  intro c hc
  obtain ⟨v,hv⟩ := attach
  have old := small (fun x => c (some x)) (by
    intro x y edge
    rcases edge with e|e
    · exact hc _ _ (Or.inl (keep x y e))
    · exact hc _ _ (Or.inr ⟨x,y,rfl,rfl,e⟩))
  have every (x : Option V) : c x = c (some v) := by
    cases x with
    | none => exact hc _ _ (Or.inl hv)
    | some x => exact old x v
  exact fun x y => (every x).trans (every y).symm

#print axioms lift_color
end Workings.WildLift
