import CyclicSize
namespace Workings.CyclicGraph

def bound (n : Nat) := 4*((n+1)/2)/3
def colorCount (n : Nat) := if n%2=1 then n else n-1

/-- For odd order the color indexed by u is reflection x ↦ 2u−x.
    For even order the last vertex attaches to the fixed point u of that reflection. -/
def RoundClosed (n u : Nat) (cut : Nat → Bool) :=
  if n%2=1 then ColorClosed n ((2*u)%n) cut else
    ColorClosed (n-1) ((2*u)%(n-1)) cut ∧ cut (n-1)=cut u

def WildSet (n : Nat) (W : List (Nat × Nat)) :=
  ∀ u < colorCount n, ∀ cut : Nat → Bool, RoundClosed n u cut →
    (∀ e ∈ W, cut e.1 = cut e.2) → ∀ i<n, ∀ j<n, cut i=cut j

theorem cyclicUpper {n : Nat} (hn : 3≤n) :
    ∃ W, Legal n W ∧ W.length ≤ bound n ∧ WildSet n W := by
  by_cases odd : n%2=1
  · obtain ⟨W,legal,size,works⟩ := roundRobin_odd hn odd
    refine ⟨W,legal,?_,?_⟩
    · unfold bound; omega
    · intro u _ cut hc hw
      exact works _ (Nat.mod_lt _ (by omega)) cut (by simpa [RoundClosed,odd] using hc) hw
  · have small : 3≤n-1 := by omega
    have smallOdd : (n-1)%2=1 := by omega
    obtain ⟨W,legal,size,works⟩ := roundRobin_odd small smallOdd
    refine ⟨W,?_,?_,?_⟩
    · intro e he; obtain ⟨x,y,ne⟩ := legal e he
      exact ⟨by omega,by omega,ne⟩
    · unfold bound; omega
    · intro u hu cut hc hw i hi j hj
      simp [colorCount,odd] at hu
      simp [RoundClosed,odd] at hc
      have old := works _ (Nat.mod_lt _ (by omega)) cut hc.1 hw
      have atU (x : Nat) (hx : x<n) : cut x = cut u := by
        by_cases eq : x=n-1
        · simpa [eq] using hc.2
        · exact old x (by omega) u hu
      exact (atU i hi).trans (atU j hj).symm

#print axioms cyclicUpper
end Workings.CyclicGraph
