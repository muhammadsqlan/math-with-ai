import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace Broadcast1485

/-- For the four neighboring squares, d is the direct-tower indicator,
    w counts their perpendicular towers, and b is the bonus indicator. -/
theorem empty_covered_needs_two_marks
    (d0 d1 d2 d3 w0 w1 w2 w3 b0 b1 b2 b3 : ℕ)
    (D0 : d0 ≤ 1) (D1 : d1 ≤ 1) (D2 : d2 ≤ 1) (D3 : d3 ≤ 1)
    (W0 : w0 ≤ 2) (W1 : w1 ≤ 2) (W2 : w2 ≤ 2) (W3 : w3 ≤ 2)
    (B0 : w0 = 2 → 1 ≤ b0) (B1 : w1 = 2 → 1 ≤ b1)
    (B2 : w2 = 2 → 1 ≤ b2) (B3 : w3 = 2 → 1 ≤ b3)
    (H0 : 2 ≤ 2*d0+d3+d1+w0) (H1 : 2 ≤ 2*d1+d0+d2+w1)
    (H2 : 2 ≤ 2*d2+d1+d3+w2) (H3 : 2 ≤ 2*d3+d2+d0+w3) :
    2 ≤ d0+d1+d2+d3+b0+b1+b2+b3 := by
  by_contra! h
  by_cases a : d0 = 1
  · have q : w2 = 2 := by omega
    have := B2 q
    omega
  by_cases b : d1 = 1
  · have q : w3 = 2 := by omega
    have := B3 q
    omega
  by_cases c : d2 = 1
  · have q : w0 = 2 := by omega
    have := B0 q
    omega
  by_cases d : d3 = 1
  · have q : w1 = 2 := by omega
    have := B1 q
    omega
  · have q0 : w0 = 2 := by omega
    have q1 : w1 = 2 := by omega
    have := B0 q0
    have := B1 q1
    omega

def on (b : Bool) : ℕ := if b then 1 else 0
def occupancy (a b c d : Bool) : ℕ := on a + on b + on c + on d
def marksSent (a b c d : Bool) : ℕ :=
  (if a || b || c || d then 2 else 0) + occupancy a b c d +
    2 * on (a && c) + 2 * on (b && d)

theorem mark_supply (a b c d : Bool) :
    marksSent a b c d ≤ 3 * occupancy a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

open scoped BigOperators

/-- Summing any conservative transfer of the local marks gives the
    finite-region lower bound. Integrating this with a tiling and
    an exhaustion is separate from this abstract accounting lemma. -/
theorem region_lower_bound {S T : Type*} (target : Finset S) (source : Finset T)
    (recv : S → ℕ) (supply towers : T → ℕ)
    (needed : ∀ i ∈ target, 2 ≤ recv i)
    (budget : ∀ i ∈ source, supply i ≤ 3 * towers i)
    (transfer : (∑ i ∈ target, recv i) ≤ ∑ i ∈ source, supply i) :
    2 * target.card ≤ 3 * (∑ i ∈ source, towers i) := by
  calc
    2 * target.card = ∑ i ∈ target, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ target, recv i := Finset.sum_le_sum needed
    _ ≤ ∑ i ∈ source, supply i := transfer
    _ ≤ ∑ i ∈ source, 3 * towers i := Finset.sum_le_sum budget
    _ = _ := by rw [Finset.mul_sum]

#print axioms empty_covered_needs_two_marks
#print axioms mark_supply
#print axioms region_lower_bound

end Broadcast1485
