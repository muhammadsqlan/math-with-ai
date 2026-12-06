import Counting
import NineSearch
namespace Workings.FanBounds
open Workings Workings.Nine

/-- Bits of m name the six colors used by edges of D. At most one lies in D. -/
def feasible (m : Nat) :=
  (List.range 13).countP (fun i => m.testBit i) == 6 &&
  (List.range 4).countP (fun i => m.testBit (9+i)) ≤ 1

def cap (m i : Nat) := if i<9 then (if m.testBit i then 4 else 2)
                       else if m.testBit i then 4 else 1
def atPoint (m c v i : Nat) :=
  if i<9 then (if i=v then cap m i else 1)
  else if m.testBit i && c==v then 4 else 1
def inSeven (m s i : Nat) :=
  if i<9 then (if s.testBit i then 3 else 0)
  else if m.testBit i then 3 else 1

def envelope (m : Nat) :=
  total 13 (cap m) ≤ 35 &&
  (List.range 9).all (fun c => (List.range 9).all (fun v =>
    total 13 (atPoint m c v) ≤ (if c=v then 19 else 16))) &&
  seven.all (fun s => total 13 (inSeven m s) ≤ 27)

/-- These are the three nontrivial union-bound totals for all color patterns.
    The degree exception can occur at only one vertex, the extra fan's center. -/
theorem allEnvelopes (m : Nat) (bound : m<8192) (yes : feasible m = true) : envelope m = true := by
  have check : (List.range 8192).all (fun i => !feasible i || envelope i) = true := by native_decide
  have h := List.all_eq_true.mp check m (List.mem_range.mpr bound)
  simpa [yes] using h

/-- If a triple has any forbidden-color witness, charge it to the row sum.
    Overlap is allowed. The predicate selects e.g. triples through a point. -/
theorem union_bound (ts : List Nat) (p : Nat → Bool) (bad : Nat → Nat → Bool) :
    ts.countP (fun t => p t && (List.range 13).any (fun i => bad i t)) ≤
    total 13 (fun i => ts.countP (fun t => p t && bad i t)) := by
  induction ts with
  | nil => simp [total_const]
  | cons t ts ih =>
    have split (i : Nat) : (t::ts).countP (fun x => p x && bad i x) =
        ts.countP (fun x => p x && bad i x) + (p t && bad i t).toNat := by
      cases h : p t && bad i t <;> simp [h]
    rw [total_congr (fun i _ => split i),total_add]
    cases h : p t && (List.range 13).any (fun i => bad i t) with
    | false => simp [h]; omega
    | true =>
      simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range] at h
      obtain ⟨ht,i,hi,hib⟩ := h
      have low := total_mono (n:=13) (f:=fun j => hit j i)
        (g:=fun j => (p t && bad j t).toNat) (by
          intro j hj; by_cases e : j=i <;> simp [hit,e,ht,hib])
      rw [total_hit,if_pos hi] at low
      have hitAny : (List.range 13).any (fun j => bad j t) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,hib⟩
      simp [ht] at low
      simp [ht,hitAny]; omega

#print axioms allEnvelopes
#print axioms union_bound
end Workings.FanBounds
