import Iso
import NineSearch
namespace Workings.Nine
open Workings.Catalogue Workings.Independent

def point (m i : Nat) := ((List.range 8).filter (fun x => m.testBit x))[i]?.getD 0
def linkOf (g : Nat) := pairs.filter fun p => adj g (point p 0) (point p 1)

def image (f : Nat → Nat) (m : Nat) : Nat :=
  pack (((List.range 9).filter (fun i => m.testBit i)).map f)

def linkView (H : Nat → Bool) (f : Nat → Nat) := pairs.filter fun p => H (image f (liftPair p))
def outerView (H : Nat → Bool) (f : Nat → Nat) := triples.filter fun t => H (image f t)
def good (H : Nat → Bool) (f : Nat → Nat) :=
  (linkView H f).map liftPair ++ outerView H f

/-- Bounds count the actual allowed triples in each labeling. A family has
    at least 49 triples, minimum degree 9, at most one degree below 12,
    and at least eight triples in each seven-set. -/
def Bounded (H : Nat → Bool) : Prop :=
  ∀ f, PermN 9 f → 49 ≤ (good H f).length ∧ passes globalBounds (good H f) = true

def partition (a b c : Nat) := a &&& b == 0 && a &&& c == 0 && b &&& c == 0 &&
  (a ||| b ||| c == 511)

/-- The three masks partition nine positions, each mask has three bits, and
    the corresponding triples after the vertex bijection f are all allowed. -/
def Perfect (H : Nat → Bool) : Prop :=
  ∃ f, PermN 9 f ∧ ∃ a ∈ subsets 9 3, ∃ b ∈ subsets 9 3, ∃ c ∈ subsets 9 3,
    partition a b c = true ∧ H (image f a) = true ∧ H (image f b) = true ∧ H (image f c) = true

private theorem pairFacts {p : Nat} (hp : p ∈ pairs) :
    ((List.range 9).filter (fun i => (liftPair p).testBit i)) = [point p 0,point p 1,8] ∧
      point p 0 < point p 1 ∧ point p 1 < 8 := by
  have closed : pairs.all (fun p => decide (
      ((List.range 9).filter (fun i => (liftPair p).testBit i)) = [point p 0,point p 1,8] ∧
      point p 0 < point p 1 ∧ point p 1 < 8)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp closed p hp)

private def rootGraph (H : Nat → Bool) (i j : Nat) :=
  decide (i ≠ j) && H (2^i ||| (2^j ||| 256))
private theorem graphSimple (H) : Simple (rootGraph H) := by
  constructor
  · intro i; simp [rootGraph]
  · intro i j; unfold rootGraph; congr 1
    · by_cases h : i=j
      · subst j; rfl
      · simp [h,Ne.symm h]
    · rw [← Nat.or_assoc, Nat.or_comm (2^i) (2^j), Nat.or_assoc]

private theorem sameLink {H g f} (perm : PermN 8 f)
    (agrees : ∀ i<8, ∀ j<8, rootGraph H (f i) (f j) = adj g i j) :
    linkView H (lift 8 f) = linkOf g := by
  apply List.filter_congr
  intro p hp
  obtain ⟨eq,lt,hi⟩ := pairFacts hp
  have lo : point p 0 < 8 := by omega
  have distinct : f (point p 0) ≠ f (point p 1) :=
    fun e => Nat.ne_of_lt lt (perm.inj _ lo _ hi e)
  have h := agrees _ lo _ hi
  simpa [image,eq,lift,Nat.ne_of_lt lo,Nat.ne_of_lt hi,pack,rootGraph,distinct] using h

private theorem localCover {x y : Nat} (hx : x ∈ triples) (hy : y ∈ triples)
    (dis : x &&& y = 0) :
    x ∈ subsets 9 3 ∧ y ∈ subsets 9 3 ∧ liftPair (255 ^^^ (x ||| y)) ∈ subsets 9 3 ∧
      partition x y (liftPair (255 ^^^ (x ||| y))) = true := by
  have check : triples.all (fun x => triples.all (fun y =>
    decide (x &&& y = 0 → x ∈ subsets 9 3 ∧ y ∈ subsets 9 3 ∧
      liftPair (255 ^^^ (x ||| y)) ∈ subsets 9 3 ∧
      partition x y (liftPair (255 ^^^ (x ||| y))) = true))) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check x hx) y hy) dis

theorem nine_from_checks {reps} (covers : Covers 8 reps)
    (checked : reps.all (fun g => checkLink (linkOf g)) = true)
    (H : Nat → Bool) (bounds : Bounded H) : Perfect H := by
  obtain ⟨k,hk,f,hf,agree⟩ := covers (rootGraph H) (graphSimple H)
  let g := reps[k]
  have hgraph : ∀ i<8, ∀ j<8, rootGraph H (f i) (f j) = adj g i j := by
    simpa [getElem!_pos, hk, g] using agree
  have hlink := sameLink hf hgraph
  let l := linkView H (lift 8 f)
  let w := outerView H (lift 8 f)
  have eq : l = linkOf g := hlink
  have hc : checkLink l = true := eq ▸ Array.all_eq_true.mp checked k hk
  have perm := perm_lift hf
  have lim := bounds _ perm
  have enough : 49 ≤ l.length + w.length := by simpa [good,l,w] using lim.1
  have bad := link_sound hc (show w.Sublist triples from List.filter_sublist) enough
    (subtract_sound lim.2)
  apply Classical.byContradiction
  intro none
  apply bad
  intro x hx y hy
  cases yes : neighbors l x y with
  | false => rfl
  | true =>
    simp only [neighbors,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at yes
    have ax := List.mem_filter.mp hx
    have ay := List.mem_filter.mp hy
    have ac := List.mem_filter.mp (show (255 ^^^ (x ||| y)) ∈ linkView H (lift 8 f) from yes.2)
    obtain ⟨tx,ty,tc,part⟩ := localCover ax.1 ay.1 yes.1
    exact False.elim (none ⟨lift 8 f,perm,x,tx,y,ty,_,tc,part,ax.2,ay.2,ac.2⟩)

end Workings.Nine
