import Independent
namespace Workings.Nine
open Workings.Independent

def subsets (n k : Nat) : List Nat :=
  (List.range (2^n)).filter (fun m => (List.range n).countP (fun i => m.testBit i) == k)

def triples := subsets 8 3
def pairs := subsets 8 2
def seven := subsets 9 7

def has (small large : Nat) : Bool := small &&& large == small

/-- The given link lists exactly those allowed triples that contain root 8.
    Its edges are encoded by their two remaining vertex bits. -/
def neighbors (link : List Nat) (x y : Nat) : Bool :=
  x &&& y == 0 && link.contains (255 ^^^ (x ||| y))

structure LowerBound where
  test : Nat → Bool
  minimum : Nat

abbrev Clauses := List (List LowerBound)
def passes (cs : Clauses) (s : List Nat) := cs.all fun alternatives =>
  alternatives.any fun b => b.minimum ≤ s.countP b.test

theorem passes_mono {cs w s} (h : List.Sublist w s) (ok : passes cs w = true) :
    passes cs s = true := by
  apply List.all_eq_true.mpr
  intro alternatives ha
  obtain ⟨cond,hc,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok alternatives ha)
  apply List.any_eq_true.mpr
  exact ⟨cond,hc,decide_eq_true (Nat.le_trans (of_decide_eq_true yes) h.countP_le)⟩

def liftPair (p : Nat) := 256 ||| p

def degreeBound (v k : Nat) : LowerBound := ⟨fun t => t.testBit v, k⟩

/-- Minimum good degree 9, at most one degree below 12, and at least
    eight good triples inside every seven-set. -/
def globalBounds : Clauses :=
  ((List.range 9).map fun v => [degreeBound v 9]) ++
  ((List.range 9).flatMap fun v => (List.range v).map fun u =>
    [degreeBound u 12, degreeBound v 12]) ++
  (seven.map fun s => [⟨fun t => has t s, 8⟩])

def subtractLink (link : List Nat) (b : LowerBound) : LowerBound :=
  ⟨b.test,b.minimum - link.countP (fun p => b.test (liftPair p))⟩
def constraints (link : List Nat) := globalBounds.map (List.map (subtractLink link))

theorem subtract_sound {link w} (yes : passes globalBounds (link.map liftPair ++ w) = true) :
    passes (constraints link) w = true := by
  apply List.all_eq_true.mpr
  intro group hg
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨b,hb,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes row hr)
  apply List.any_eq_true.mpr
  refine ⟨subtractLink link b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
  simp [subtractLink,List.countP_append,List.countP_map,Function.comp_def] at ok ⊢
  omega

def pack : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| pack xs

theorem packed (xs : List Nat) (i : Nat) : (pack xs).testBit i = xs.contains i := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack,Nat.testBit_or,Nat.testBit_two_pow,ih,eq_comm]

def quick (code x y : Nat) := x &&& y == 0 && code.testBit (255 ^^^ (x ||| y))
theorem quick_eq (l : List Nat) : quick (pack l) = neighbors l := by
  funext x y
  simp [quick,neighbors,packed]

def checkLink (link : List Nat) : Bool :=
  refute (quick (pack link)) (passes (constraints link)) (49-link.length) 58 triples

theorem link_sound {link w : List Nat} (check : checkLink link = true) (sub : w.Sublist triples)
    (size : 49 ≤ link.length + w.length) (bounds : passes (constraints link) w = true) :
    ¬ Independent (neighbors link) w := by
  intro safe
  have distinct : triples.Nodup := List.Pairwise.filter _ List.nodup_range
  have h := refute_sound _ _ _ 58 (fun h => passes_mono h) sub distinct safe
    (show 49-link.length ≤ w.length by omega) bounds
  simp [checkLink,quick_eq,h] at check

end Workings.Nine
