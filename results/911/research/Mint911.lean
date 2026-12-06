import Init

namespace Mint911

abbrev Load := Nat × Nat
def plan : List Load :=
  [(4,0), (8,1), (8,2), (14,1), (18,6), (20,10), (21,19), (35,38), (0,56)]
def cost (xs : List Load) := (xs.map (fun u => max u.1 u.2)).sum
def sums : List Load → List Load
  | [] => [(0,0)]
  | v :: vs =>
    let t := sums vs
    t ++ t.map (fun u => (u.1 + v.1, u.2 + v.2))

abbrev before (a b : Load) := a.1 * b.2 < b.1 * a.2
abbrev apart (a b : Load) := a.1 * b.2 ≠ b.1 * a.2
def cmp (a b : Load) := decide (before a b)
def rising : List Load → Bool
  | a :: b :: t => cmp a b && rising (b :: t)
  | _ => true

theorem before_trans {a b c : Load} (h : before a b) (k : before b c) :
    before a c := by
  apply Nat.lt_of_mul_lt_mul_right (a := b.1 * b.2)
  calc
    _ = (a.1 * b.2) * (b.1 * c.2) := by ac_rfl
    _ < (b.1 * a.2) * (c.1 * b.2) := Nat.mul_lt_mul_of_lt_of_lt h k
    _ = _ := by ac_rfl

theorem rising_pairwise : ∀ xs : List Load, rising xs = true → xs.Pairwise before
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: xs, h => by
    have hh : before a b ∧ rising (b :: xs) = true := by
      simpa [rising, cmp] using h
    have hb := rising_pairwise (b :: xs) hh.2
    refine .cons (fun z hz => ?_) hb
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hh.1
    · exact before_trans hh.1 ((List.pairwise_cons.mp hb).1 z hz)

theorem sound {xs : List Load} (h : rising (xs.mergeSort cmp) = true) :
    xs.Pairwise apart := by
  have hd : (xs.mergeSort cmp).Pairwise apart :=
    (rising_pairwise _ h).imp (fun hab => Nat.ne_of_lt hab)
  exact hd.perm (List.mergeSort_perm _ _) (fun hab => Ne.symm hab)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem claim911 : ∃ xs : List Load, xs.length = 9 ∧
    xs.all (fun u => u.1 + u.2 > 0) = true ∧ cost xs = 187 ∧
    cost xs ≤ 192 ∧ (sums xs).tail.Pairwise apart := by
  refine ⟨plan, by decide, by decide, by decide, by decide, sound ?_⟩
  decide_cbv

#print axioms claim911
end Mint911
