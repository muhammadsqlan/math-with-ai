import Counting
import Iso
namespace Workings.FourSet
open Workings Workings.Catalogue

private theorem eval_hit (n a : Nat) (ha : a<n) (g : Nat → Nat) :
    total n (fun j => g j * hit j a) = g a := by
  have eq (j : Nat) (_ : j<n) : g j * hit j a = g a * hit j a := by
    by_cases h : j=a <;> simp [hit,h]
  rw [total_congr eq,total_factor,total_hit,if_pos ha,Nat.mul_one]

theorem sum_perm {n f} (p : PermN n f) (g : Nat → Nat) :
    total n (fun i => g (f i)) = total n g := by
  calc
    _ = total n (fun i => total n (fun j => g j * hit j (f i))) :=
      total_congr (fun i hi => (eval_hit _ _ (p.bound _ hi) g).symm)
    _ = total n (fun j => total n (fun i => g j * hit j (f i))) := total_swap _ _ _
    _ = _ := by
      apply total_congr; intro j hj
      obtain ⟨v,hv,rfl⟩ := p.onto j hj
      have eq (i : Nat) (hi : i<n) : hit (f v) (f i) = hit i v := by
        by_cases same : i=v
        · simp [same,hit]
        · have diff : f v ≠ f i := fun h => same (p.inj _ hv _ hi h).symm
          simp [hit,diff,same]
      rw [total_factor,total_congr eq,total_hit,if_pos hv,Nat.mul_one]

abbrev Quad := Nat → Nat → Nat → Nat → Nat
def sum4 (F : Quad) := total 13 fun a => total 13 fun b =>
  total 13 fun c => total 13 fun d => F a b c d
def pull (f : Nat → Nat) (F : Quad) : Quad := fun a b c d => F (f a) (f b) (f c) (f d)

theorem sum_pull (f) (p : PermN 13 f) (F : Quad) : sum4 (pull f F) = sum4 F := by
  unfold sum4 pull
  rw [sum_perm p (fun a => total 13 fun b => total 13 fun c => total 13 fun d =>
    F a (f b) (f c) (f d))]
  apply total_congr; intro a _
  rw [sum_perm p (fun b => total 13 fun c => total 13 fun d => F a b (f c) (f d))]
  apply total_congr; intro b _
  rw [sum_perm p (fun c => total 13 fun d => F a b c (f d))]
  apply total_congr; intro c _
  exact sum_perm p (F a b c)

def distinct (a b c d : Nat) := a != b && a != c && a != d && b != c && b != d && c != d
def inside (a b c d x : Nat) := a == x || b == x || c == x || d == x

/-- In a row's own coordinates its pairs are (0,1),...,(10,11) and it misses 12. -/
def internalEdges (a b c d : Nat) := total 6 (fun t =>
  (inside a b c d (2*t) && inside a b c d (2*t+1)).toNat)
def charge (a b c d : Nat) := if distinct a b c d then
  let k := internalEdges a b c d
  (if 2≤k then 2 else 0) + (if inside a b c d 12 then k else 0)
  else 0
def required : Quad := fun a b c d => if distinct a b c d then 2 else 0

private theorem oneRow : sum4 charge = 2160 := by native_decide
private theorem allFour : sum4 required = 34320 := by native_decide

private theorem interchange (F : Nat → Quad) :
    sum4 (fun a b c d => total 13 (fun i => F i a b c d)) = total 13 (fun i => sum4 (F i)) := by
  unfold sum4
  have inner (a b c) := total_swap 13 13 (fun d i => F i a b c d)
  simp only [inner]
  have inner' (a b) := total_swap 13 13 (fun c i => total 13 (F i a b c))
  simp only [inner']
  have inner'' (a) := total_swap 13 13 (fun b i => total 13 fun c => total 13 (F i a b c))
  simp only [inner'']
  apply total_swap

/-- There exists a distinct four-set with aggregate charge at most one.
    Thus no color repeats internally and at most one internally named edge occurs. -/
theorem exists_good_four (row : Nat → Nat → Nat) (p : ∀ i<13, PermN 13 (row i)) :
    ∃ a<13, ∃ b<13, ∃ c<13, ∃ d<13, distinct a b c d = true ∧
      total 13 (fun i => pull (row i) charge a b c d) ≤ 1 := by
  let F := fun i => pull (row i) charge
  apply Classical.byContradiction
  intro none
  have h : sum4 required ≤ sum4 (fun a b c d => total 13 (fun i => F i a b c d)) := by
    apply total_mono; intro a ha; apply total_mono; intro b hb
    apply total_mono; intro c hc; apply total_mono; intro d hd
    cases e : distinct a b c d with
    | false => simp [required,e]
    | true =>
      have fail : ¬total 13 (fun i => F i a b c d) ≤ 1 :=
        fun hh => none ⟨a,ha,b,hb,c,hc,d,hd,e,hh⟩
      simp [required,e]; omega
  have eq (i : Nat) (hi : i<13) : sum4 (F i) = 2160 := (sum_pull _ (p i hi) _).trans oneRow
  rw [allFour,interchange,total_congr eq,total_const] at h
  omega

#print axioms exists_good_four
end Workings.FourSet
